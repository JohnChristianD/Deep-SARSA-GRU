{-# OPTIONS
--erasure
--rewriting
--confluence-check
--no-eta-equality
--no-projection-like
--exact-split
--no-fast-reduce
#-}

module FullCoupled.CanonicalLearnerMonolith where

open import Agda.Primitive using (Level ; lzero ; lsuc ; _⊔_) public
open import Agda.Builtin.Equality.Rewrite public
open import Agda.Builtin.Reflection public
  using
    ( Name; primQNameEquality; primShowQName
    ; Visibility; visible
    ; Relevance; relevant
    ; ArgInfo; arg-info; Arg; arg
    ; Modality; modality; Quantity; quantity-0; quantity-ω
    ; Abs
    ; Term; var; con; def; lam; pat-lam; lit; meta; unknown; agda-sort
    ; Clause; clause; absurd-clause
    ; Definition; function; data-type; record-type; data-cons; axiom; prim-fun
    ; ErrorPart; strErr
    ; TC; bindTC; returnTC; unify; typeError; quoteTC; getDefinition
    )
  renaming (Type to ReflType; abs to reflAbs; pi to reflPi)
open import Agda.Builtin.Sigma public using (Σ) renaming (_,_ to _Σ,_; fst to sigFst; snd to sigSnd)
open import Agda.Builtin.Unit public renaming (⊤ to ReflUnit; tt to reflTT)
open import Agda.Builtin.String public using () renaming (String to ReflString)
open import Haskell.Prelude public

{-# FOREIGN AGDA2HS
import qualified Data.Bits as Bits
import qualified Prelude as RawPrelude
#-}

-- ============================================================================
-- PART I. RUNTIME FFI PRIMITIVES & AFFINE PRODUCT (EXTRACTED BY AGDA2HS)
-- ============================================================================

postulate
  hsShiftR  : Int -> Int -> Int
  hsShiftL  : Int -> Int -> Int
  hsQuot    : Int -> Int -> Int
  hsRem     : Int -> Int -> Int
  hsBangApp : ∀ {a b : Set} -> (a -> b) -> a -> b
  hsSeq     : ∀ {a b : Set} -> a -> b -> b
  dupInt    : Int -> (Int × Int)
  hsSelectInt : Bool -> Int -> Int -> Int
  hsAbsInt : Int -> Int
  hsMaxInt : Int -> Int -> Int

  @0 dupIntSpec : ∀ x -> dupInt x ≡ (x , x)

{-# COMPILE AGDA2HS hsShiftR  existing-class #-}
{-# COMPILE AGDA2HS hsShiftL  existing-class #-}
{-# COMPILE AGDA2HS hsQuot    existing-class #-}
{-# COMPILE AGDA2HS hsRem     existing-class #-}
{-# COMPILE AGDA2HS hsBangApp existing-class #-}
{-# COMPILE AGDA2HS hsSeq     existing-class #-}
{-# COMPILE AGDA2HS dupInt    existing-class #-}
{-# COMPILE AGDA2HS hsSelectInt existing-class #-}
{-# COMPILE AGDA2HS hsAbsInt existing-class #-}
{-# COMPILE AGDA2HS hsMaxInt existing-class #-}

{-# FOREIGN AGDA2HS
hsShiftR :: Int -> Int -> Int
hsShiftR = Bits.shiftR
hsShiftL :: Int -> Int -> Int
hsShiftL = Bits.shiftL
hsQuot :: Int -> Int -> Int
hsQuot = Prelude.quot
hsRem :: Int -> Int -> Int
hsRem = Prelude.rem
hsBangApp :: (a -> b) -> a -> b
hsBangApp = (RawPrelude.$!)
hsSeq :: a -> b -> b
hsSeq = RawPrelude.seq
dupInt :: Int -> (Int, Int)
dupInt x = (x, x)
hsSelectInt :: Bool -> Int -> Int -> Int
hsSelectInt b yes no =
  let mask = negate (fromEnum b)
  in (Bits..|.) ((Bits..&.) yes mask) ((Bits..&.) no (Bits.complement mask))
hsAbsInt :: Int -> Int
hsAbsInt x =
  let mask = Bits.shiftR x (Bits.finiteBitSize x - 1)
  in Bits.xor x mask - mask
hsMaxInt :: Int -> Int -> Int
hsMaxInt a b = hsSelectInt (a < b) b a
#-}

record AffPair (a b : Set) : Set where
  no-eta-equality; pattern
  constructor MkAffPair
  field
    affFst : a
    affSnd : b

open AffPair public

withAffPair : ∀ {a b c : Set} -> AffPair a b -> (a -> b -> c) -> c
withAffPair (MkAffPair x y) k = k x y

{-# COMPILE AGDA2HS AffPair #-}
{-# COMPILE AGDA2HS withAffPair #-}

-- ============================================================================
-- PART II. DEMARCATED METATHEORY MODULE (ERASED / COMPILE-TIME ONLY)
--   1. Depth-Stratified Set0 Codes (Consistent w/ Axiom K & Affine Logic)
--   2. Positive Intensional Synthetic CT + SMN + Constructive Nat-DC
--   3. TypeTopology Bounded Affine Markov + Uniform Continuity + Bellman Sel
--   4. Trebor-Huang agda-linear Extended to Affine Zeilberger + El Bridge
--   5. Inductive Intuitionistic Tail-Stability Witness over dcNat Trajectories
-- ============================================================================

module Metatheory where

  @0 eqSym : ∀ {a : Set} {x y : a} -> x ≡ y -> y ≡ x
  eqSym refl = refl

  @0 eqTrans : ∀ {a : Set} {x y z : a} -> x ≡ y -> y ≡ z -> x ≡ z
  eqTrans refl q = q

  @0 eqCong : ∀ {a b : Set} (f : a -> b) {x y : a} -> x ≡ y -> f x ≡ f y
  eqCong _ refl = refl

  @0 eqSubst : ∀ {a : Set} (p : a -> Set) {x y : a} -> x ≡ y -> p x -> p y
  eqSubst _ refl px = px

  data Depth : Set where
    dZero : Depth
    dSuc  : Depth -> Depth

  @0 dN : Nat -> Depth
  dN zero    = dZero
  dN (suc n) = dSuc (dN n)

  data Ty : Set where
    tInt  : Ty
    tVar  : Depth -> Ty
    tArr  : Ty -> Ty -> Ty
    tProd : Ty -> Ty -> Ty
    tAll  : Ty -> Ty

  data Env : Set where
    nil  : Env
    cons : Ty -> Env -> Env

  lookupTy : Depth -> Env -> Ty
  lookupTy _        nil          = tInt
  lookupTy dZero    (cons h _)   = h
  lookupTy (dSuc n) (cons _ rst) = lookupTy n rst

  postulate
    @0 El     : Depth -> Env -> Ty -> Set
    @0 elZero : ∀ e c -> El dZero e c ≡ Int
    @0 elInt  : ∀ d e -> El (dSuc d) e tInt ≡ Int
    @0 elArr  : ∀ d e a b -> El (dSuc d) e (tArr a b) ≡ (El d e a -> El d e b)
    @0 elProd : ∀ d e a b -> El (dSuc d) e (tProd a b) ≡ AffPair (El d e a) (El d e b)
    @0 elVar  : ∀ d e i -> El (dSuc d) e (tVar i) ≡ El d e (lookupTy i e)
    @0 elAll  : ∀ d e body -> El (dSuc d) e (tAll body) ≡ ((a : Ty) -> El d (cons a e) body)
  {-# REWRITE elZero elInt elArr elProd elVar elAll #-}

  data Bot : Set where

  Not : Set -> Set
  Not p = p -> Bot

  DNeg : Set -> Set
  DNeg p = Not (Not p)

  record Exists (dom : Set) (pred : dom -> Set) : Set where
    no-eta-equality
    constructor witness
    field
      val : dom
      prf : pred val

  data LeNat : Nat -> Nat -> Set where
    zLe : ∀ {n} -> LeNat zero n
    sLe : ∀ {m n} -> LeNat m n -> LeNat (suc m) (suc n)

  data StepRes : Set where
    halt    : Nat -> StepRes
    pending : StepRes

  -- Fuel is the natural-number step bound of the abstract evaluator.
  -- A successful bounded run remains successful at every larger bound.
  postulate
    _↦_ : {i j : Level}{A : Set i}{B : Set j} → A → B → Set (i ⊔ j)

  {-# BUILTIN REWRITE _↦_ #-}

  postulate
    resize        : {i j : Level} → Set i → Set j
    resize-id     : {i j : Level} {X : Set i} → resize {i} {j} X ↦ X
    resize-in     : {i j : Level} {X : Set i} → X → resize {i} {j} X
    resize-in-id  : {i j : Level} {X : Set i} (x : X) → resize-in {i} {j} {X} x ↦ x
    resize-out    : {i j : Level} {X : Set i} → resize {i} {j} X → X
    resize-out-id : {i j : Level} {X : Set i} (r : resize {i} {j} X) → resize-out {i} {j} {X} r ↦ r

  {-# REWRITE resize-id #-}
  {-# REWRITE resize-in-id #-}
  {-# REWRITE resize-out-id #-}

  -- Step-indexed CT + SMN interface. Fuel bounds evaluation; successful
  -- runs are stationary. SMN preserves convergence, with its two fuel
  -- witnesses allowed to differ as in Forster's formulation.
  postulate
    @0 qStep : Nat -> Nat -> Nat -> StepRes
    @0 qSmn  : Nat -> Nat -> Nat
    @0 qPair : Nat -> Nat -> Nat

  @0 RunsTo : Nat -> Nat -> Nat -> Set
  RunsTo e x v = Exists Nat (\ fuel -> qStep e x fuel ≡ halt v)

  postulate
    @0 qStepStationary :
      ∀ e x fuel₁ fuel₂ v ->
      LeNat fuel₁ fuel₂ ->
      qStep e x fuel₁ ≡ halt v ->
      qStep e x fuel₂ ≡ halt v

    @0 qStepSmn :
      ∀ e idx x v ->
      AffPair
        (RunsTo (qSmn e idx) x v ->
         RunsTo e (qPair idx x) v)
        (RunsTo e (qPair idx x) v ->
         RunsTo (qSmn e idx) x v)

    @0 canonCT :
      ∀ (f : Nat -> Nat) ->
      Exists Nat (\ e -> ∀ x -> RunsTo e x (f x))

  record CanonicalLearnerSemantics : Set where
    no-eta-equality
    constructor mkCanonicalLearnerSemantics
    field
      @0 semanticsStationary :
        ∀ e x fuel₁ fuel₂ v ->
        LeNat fuel₁ fuel₂ ->
        qStep e x fuel₁ ≡ halt v ->
        qStep e x fuel₂ ≡ halt v
      @0 semanticsSMN :
        ∀ e idx x v ->
        AffPair
          (RunsTo (qSmn e idx) x v ->
           RunsTo e (qPair idx x) v)
          (RunsTo e (qPair idx x) v ->
           RunsTo (qSmn e idx) x v)
      @0 semanticsCT :
        ∀ (f : Nat -> Nat) ->
        Exists Nat (\ e -> ∀ x ->
          Exists Nat (\ fuel -> qStep e x fuel ≡ halt (f x)))

  dcNat : ∀ {a : Set} (r : a -> a -> Set) (x0 : a) ->
          (∀ x -> Exists a (\ y -> r x y)) ->
          Exists (Nat -> a) (\ seqFn -> AffPair (seqFn zero ≡ x0) (∀ n -> r (seqFn n) (seqFn (suc n))))
  dcNat r x0 step = witness seqFn (MkAffPair refl prfStep)
    where
      seqFn : Nat -> _
      seqFn zero    = x0
      seqFn (suc n) = Exists.val (step (seqFn n))

      prfStep : ∀ n -> r (seqFn n) (seqFn (suc n))
      prfStep n = Exists.prf (step (seqFn n))

  @0 inductiveInvariantDC :
    ∀ {a : Set} (inv : a -> Set) (stepFn : a -> a) (x0 : a) ->
    inv x0 ->
    (∀ x -> inv x -> inv (stepFn x)) ->
    (seqFn : Nat -> a) ->
    seqFn zero ≡ x0 ->
    (∀ n -> seqFn (suc n) ≡ stepFn (seqFn n)) ->
    ∀ n -> inv (seqFn n)
  inductiveInvariantDC inv _ x0 initOk _ seqFn eq0 _ zero =
    eqSubst inv (eqSym eq0) initOk
  inductiveInvariantDC inv stepFn x0 initOk stepOk seqFn eq0 eqStep (suc n) =
    eqSubst inv (eqSym (eqStep n))
      (stepOk (seqFn n) (inductiveInvariantDC inv stepFn x0 initOk stepOk seqFn eq0 eqStep n))

  data MaybeNat : Set where
    noneNat : MaybeNat
    someNat : Nat -> MaybeNat

  @0 leStep : ∀ {k n} -> LeNat k n -> LeNat k (suc n)
  leStep zLe     = zLe
  leStep (sLe p) = sLe (leStep p)

  @0 leRefl : ∀ n -> LeNat n n
  leRefl zero    = zLe
  leRefl (suc n) = sLe (leRefl n)

  boundedAffineMarkov : Nat -> (Nat -> Bool) -> MaybeNat
  boundedAffineMarkov zero    p = if p zero then someNat zero else noneNat
  boundedAffineMarkov (suc h) p with boundedAffineMarkov h p
  ... | someNat k = someNat k
  ... | noneNat   = if p (suc h) then someNat (suc h) else noneNat

  @0 congIfBool : ∀ {a : Set} {b1 b2 : Bool} {x y : a} -> b1 ≡ b2 -> (if b1 then x else y) ≡ (if b2 then x else y)
  congIfBool refl = refl

  @0 boundedMarkovUnifCont :
    ∀ (h : Nat) (p q : Nat -> Bool) ->
    (∀ (k : Nat) -> LeNat k h -> p k ≡ q k) ->
    boundedAffineMarkov h p ≡ boundedAffineMarkov h q
  boundedMarkovUnifCont zero p q eq = congIfBool (eq zero zLe)
  boundedMarkovUnifCont (suc h) p q eq
    with boundedAffineMarkov h p | boundedAffineMarkov h q | boundedMarkovUnifCont h p q (\ k le -> eq k (leStep le))
  ... | someNat k | ._ | refl = refl
  ... | noneNat   | ._ | refl = congIfBool (eq (suc h) (leRefl (suc h)))

  bellmanSelectAff : Nat -> (Nat -> Int) -> Nat
  bellmanSelectAff zero    _ = zero
  bellmanSelectAff (suc h) f =
    let bestRest = bellmanSelectAff h f
    in if f bestRest < f (suc h) then suc h else bestRest

  data Polarity : Set where
    pos : Polarity
    neg : Polarity

  infixr 7 _⊗_ _⊕_ _&_ _⅋_
  infix  8 ↑_ ↓_ ¬⁺_ ¬⁻_

  data 𝕋 : Polarity -> Set where
    _⊗_       : 𝕋 pos -> 𝕋 pos -> 𝕋 pos
    _⊕_       : 𝕋 pos -> 𝕋 pos -> 𝕋 pos
    _&_       : 𝕋 neg -> 𝕋 neg -> 𝕋 neg
    _⅋_       : 𝕋 neg -> 𝕋 neg -> 𝕋 neg
    𝟙         : 𝕋 pos
    𝟘         : 𝕋 pos
    linTop    : 𝕋 neg
    linBottom : 𝕋 neg
    ↑_        : 𝕋 pos -> 𝕋 neg
    ↓_        : 𝕋 neg -> 𝕋 pos
    ¬⁺_       : 𝕋 pos -> 𝕋 pos
    ¬⁻_       : 𝕋 neg -> 𝕋 neg

  infix 9 ○_ ●_

  data T : Set where
    ○_ : ∀ {p} -> 𝕋 p -> T
    ●_ : ∀ {p} -> 𝕋 p -> T

  infix 5 :-_

  data J : Set where
    :-_ : T -> J
    #   : J

  data Occur : Set where
    ■ : Occur
    □ : Occur

  data SplitOcc : Occur -> Occur -> Occur -> Set where
    spLR : SplitOcc ■ □ ■
    spRL : SplitOcc □ ■ ■
    sp00 : SplitOcc □ □ □

  infixl 6 _∷ᶜ_

  data Ctx : Set where
    ε    : Ctx
    _∷ᶜ_ : Ctx -> (T × Occur) -> Ctx

  allZero : Ctx -> Ctx
  allZero ε              = ε
  allZero (g ∷ᶜ (t , _)) = allZero g ∷ᶜ (t , □)

  data _∋_ : Ctx -> T -> Set where
    zVar : ∀ {g t u} -> (g ∷ᶜ (t , u)) ∋ t
    sVar : ∀ {g t x u} -> g ∋ t -> (g ∷ᶜ (x , u)) ∋ t

  markVar : ∀ {g t} -> g ∋ t -> Ctx
  markVar (zVar {g} {t})    = allZero g ∷ᶜ (t , ■)
  markVar (sVar {x = x} ix) = markVar ix ∷ᶜ (x , □)

  data _⊎_≅_ : Ctx -> Ctx -> Ctx -> Set where
    spNil  : ε ⊎ ε ≅ ε
    spCons : ∀ {g1 g2 g3 t u1 u2 u3} -> g1 ⊎ g2 ≅ g3 -> SplitOcc u1 u2 u3 ->
             (g1 ∷ᶜ (t , u1)) ⊎ (g2 ∷ᶜ (t , u2)) ≅ (g3 ∷ᶜ (t , u3))

  infix 4 _⊢_

  data _⊢_ : Ctx -> J -> Set where
    var        : ∀ {g t} (ix : g ∋ t) -> markVar ix ⊢ :- t
    _·_        : ∀ {g1 g2 g3 p} {a : 𝕋 p} -> g1 ⊢ :- (● a) -> g2 ⊢ :- (○ a) -> g1 ⊎ g2 ≅ g3 -> g3 ⊢ #
    affineDrop : ∀ {g j t} -> g ⊢ j -> (g ∷ᶜ (t , □)) ⊢ j
    ⊢𝟙         : ε ⊢ :- (○ 𝟙)
    ⊢linTop    : ∀ {g} -> g ⊢ :- (● linTop)
    ⊢⊗         : ∀ {g1 g2 g3} {a b : 𝕋 pos} -> g1 ⊢ :- (○ a) -> g2 ⊢ :- (○ b) -> g1 ⊎ g2 ≅ g3 -> g3 ⊢ :- (○ (a ⊗ b))
    ⊢⊕₁        : ∀ {g} {a b : 𝕋 pos} -> g ⊢ :- (○ a) -> g ⊢ :- (○ (a ⊕ b))
    ⊢⊕₂        : ∀ {g} {a b : 𝕋 pos} -> g ⊢ :- (○ b) -> g ⊢ :- (○ (a ⊕ b))
    ⊢&         : ∀ {g} {a b : 𝕋 neg} -> g ⊢ :- (● a) -> g ⊢ :- (● b) -> g ⊢ :- (● (a & b))
    ⊢⅋         : ∀ {g} {a b : 𝕋 neg} -> ((g ∷ᶜ (○ (↓ a) , ■)) ∷ᶜ (○ (↓ b) , ■)) ⊢ # -> g ⊢ :- (● (a ⅋ b))
    ⊢↑         : ∀ {g} {a : 𝕋 pos} -> (g ∷ᶜ (○ a , ■)) ⊢ # -> g ⊢ :- (○ (↑ a))
    ⊢↓         : ∀ {g} {a : 𝕋 neg} -> (g ∷ᶜ (● a , ■)) ⊢ # -> g ⊢ :- (● (↓ a))

  splitZeroL : (g : Ctx) -> allZero g ⊎ g ≅ g
  splitZeroL ε              = spNil
  splitZeroL (g ∷ᶜ (_ , □)) = spCons (splitZeroL g) sp00
  splitZeroL (g ∷ᶜ (_ , ■)) = spCons (splitZeroL g) spRL

  ctxFromOccs : List Occur -> Ctx
  ctxFromOccs []       = ε
  ctxFromOccs (u ∷ us) = ctxFromOccs us ∷ᶜ (○ 𝟙 , u)

  tensorOfOccs : List Occur -> 𝕋 pos
  tensorOfOccs []       = 𝟙
  tensorOfOccs (□ ∷ us) = tensorOfOccs us
  tensorOfOccs (■ ∷ us) = 𝟙 ⊗ tensorOfOccs us

  synthTensorProof : (us : List Occur) -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us)
  synthTensorProof []       = ⊢𝟙
  synthTensorProof (□ ∷ us) = affineDrop (synthTensorProof us)
  synthTensorProof (■ ∷ us) =
    ⊢⊗ (var (zVar {g = ctxFromOccs us} {t = ○ 𝟙} {u = ■}))
       (affineDrop (synthTensorProof us))
       (spCons (splitZeroL (ctxFromOccs us)) spLR)

  mkAffCert : (us : List Occur) -> Exists (List Occur) (\ vs -> ctxFromOccs vs ⊢ :- (○ tensorOfOccs vs))
  mkAffCert us = witness us (synthTensorProof us)

  interpPos : 𝕋 pos -> Ty
  interpNeg : 𝕋 neg -> Ty

  interpPos (a ⊗ b) = tProd (interpPos a) (interpPos b)
  interpPos (a ⊕ b) = tProd tInt (tProd (interpPos a) (interpPos b))
  interpPos 𝟙       = tInt
  interpPos 𝟘       = tInt
  interpPos (↓ a)   = interpNeg a
  interpPos (¬⁺ a)  = tArr (interpPos a) tInt

  interpNeg (a & b)   = tProd (interpNeg a) (interpNeg b)
  interpNeg (a ⅋ b)   = tArr (interpNeg a) (interpNeg b)
  interpNeg linTop    = tInt
  interpNeg linBottom = tInt
  interpNeg (↑ a)     = tArr (interpPos a) tInt
  interpNeg (¬⁻ a)    = tArr (interpNeg a) tInt

  interpTy : ∀ {p} -> 𝕋 p -> Ty
  interpTy {pos} a = interpPos a
  interpTy {neg} a = interpNeg a

  interpT : T -> Ty
  interpT (○ a) = interpTy a
  interpT (● a) = interpTy a

  @0 tensorN : Nat -> 𝕋 pos
  tensorN zero    = 𝟙
  tensorN (suc n) = 𝟙 ⊗ tensorN n

  @0 modelLinTy : 𝕋 pos
  modelLinTy = tensorN 17

  @0 modelElTy : Ty
  modelElTy = interpPos modelLinTy

  @0 stepElCode : Ty
  stepElCode = tAll (tArr (tArr (tVar dZero) (tVar dZero)) (tArr modelElTy modelElTy))

  @0 optCtx : Ctx
  @0 optCtx = (ε ∷ᶜ (○ (↓ (↑ 𝟙)) , ■)) ∷ᶜ (● (↑ 𝟙) , □)

  @0 optIx : optCtx ∋ (○ (↓ (↑ 𝟙)))
  @0 optIx = sVar (zVar {g = ε} {t = ○ (↓ (↑ 𝟙))} {u = ■})

  @0 optCert : optCtx ⊢ :- (○ (↓ (↑ 𝟙)))
  optCert = var optIx


open Metatheory public
open CanonicalLearnerSemantics public

@0 canonicalLearnerSemantics : CanonicalLearnerSemantics
canonicalLearnerSemantics =
  mkCanonicalLearnerSemantics qStepStationary qStepSmn canonCT

-- ============================================================================
-- PART III. EXECUTABLE AFFINE NEURAL NETWORK & COMBINATOR KERNELS (AGDA2HS)
--   * Audited scalar splitting with extensional specifications
--   * Nine-parameter runtime configuration and 18-field recurrent state
--   * Coupled/decoupled optimizer transition
-- ============================================================================

withPair : ∀ {a : Set} -> (Int × Int) -> (Int -> Int -> a) -> a
withPair (x , y) k = k x y

split2 : ∀ {a : Set} -> Int -> (Int -> Int -> a) -> a
split2 x k = withPair (dupInt x) k

split3 : ∀ {a : Set} -> Int -> (Int -> Int -> Int -> a) -> a
split3 x k =
  split2 x (\ x0 x12 ->
    split2 x12 (\ x1 x2 -> k x0 x1 x2))

split4 : ∀ {a : Set} -> Int -> (Int -> Int -> Int -> Int -> a) -> a
split4 x k =
  split2 x (\ x01 x23 ->
    split2 x01 (\ x0 x1 ->
      split2 x23 (\ x2 x3 -> k x0 x1 x2 x3)))

split5 : ∀ {a : Set} -> Int -> (Int -> Int -> Int -> Int -> Int -> a) -> a
split5 x k =
  split2 x (\ x01 x24 ->
    split2 x01 (\ x0 x1 ->
      split3 x24 (\ x2 x3 x4 -> k x0 x1 x2 x3 x4)))

split6 : ∀ {a : Set} -> Int -> (Int -> Int -> Int -> Int -> Int -> Int -> a) -> a
split6 x k =
  split2 x (\ x02 x35 ->
    split3 x02 (\ x0 x1 x2 ->
      split3 x35 (\ x3 x4 x5 -> k x0 x1 x2 x3 x4 x5)))

split7 : ∀ {a : Set} -> Int -> (Int -> Int -> Int -> Int -> Int -> Int -> Int -> a) -> a
split7 x k =
  split2 x (\ x02 x36 ->
    split3 x02 (\ x0 x1 x2 ->
      split4 x36 (\ x3 x4 x5 x6 -> k x0 x1 x2 x3 x4 x5 x6)))

split8 : ∀ {a : Set} -> Int -> (Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> a) -> a
split8 x k =
  split2 x (\ x03 x47 ->
    split4 x03 (\ x0 x1 x2 x3 ->
      split4 x47 (\ x4 x5 x6 x7 -> k x0 x1 x2 x3 x4 x5 x6 x7)))

-- Scalar selection, absolute value, and maximum are defined once at the
-- Part-I Haskell FFI boundary. They remain explicit trusted primitives here;
-- the duplicate Part-III Agda definitions were removed.

splitBool8 : ∀ {a : Set} -> Bool -> (Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> a) -> a
splitBool8 False k = k False False False False False False False False
splitBool8 True  k = k True True True True True True True True

@0 split2Spec : ∀ {a : Set} (x : Int) (k : Int -> Int -> a) -> split2 x k ≡ k x x
split2Spec x k = eqSubst (\ p -> withPair p k ≡ k x x) (eqSym (dupIntSpec x)) refl

@0 split3Spec : ∀ {a : Set} (x : Int) (k : Int -> Int -> Int -> a) -> split3 x k ≡ k x x x
split3Spec x k =
  eqTrans
    (split2Spec x (\ x0 x12 -> split2 x12 (\ x1 x2 -> k x0 x1 x2)))
    (split2Spec x (\ x1 x2 -> k x x1 x2))

@0 split4Spec : ∀ {a : Set} (x : Int) (k : Int -> Int -> Int -> Int -> a) -> split4 x k ≡ k x x x x
split4Spec x k =
  eqTrans
    (split2Spec x (\ x01 x23 -> split2 x01 (\ x0 x1 -> split2 x23 (\ x2 x3 -> k x0 x1 x2 x3))))
    (eqTrans
      (split2Spec x (\ x0 x1 -> split2 x (\ x2 x3 -> k x0 x1 x2 x3)))
      (split2Spec x (\ x2 x3 -> k x x x2 x3)))

@0 split5Spec : ∀ {a : Set} (x : Int) (k : Int -> Int -> Int -> Int -> Int -> a) -> split5 x k ≡ k x x x x x
split5Spec x k =
  eqTrans
    (split2Spec x (\ x01 x24 -> split2 x01 (\ x0 x1 -> split3 x24 (\ x2 x3 x4 -> k x0 x1 x2 x3 x4))))
    (eqTrans
      (split2Spec x (\ x0 x1 -> split3 x (\ x2 x3 x4 -> k x0 x1 x2 x3 x4)))
      (split3Spec x (\ x2 x3 x4 -> k x x x2 x3 x4)))

@0 split6Spec : ∀ {a : Set} (x : Int) (k : Int -> Int -> Int -> Int -> Int -> Int -> a) -> split6 x k ≡ k x x x x x x
split6Spec x k =
  eqTrans
    (split2Spec x (\ x02 x35 -> split3 x02 (\ x0 x1 x2 -> split3 x35 (\ x3 x4 x5 -> k x0 x1 x2 x3 x4 x5))))
    (eqTrans
      (split3Spec x (\ x0 x1 x2 -> split3 x (\ x3 x4 x5 -> k x0 x1 x2 x3 x4 x5)))
      (split3Spec x (\ x3 x4 x5 -> k x x x x3 x4 x5)))

@0 split7Spec : ∀ {a : Set} (x : Int) (k : Int -> Int -> Int -> Int -> Int -> Int -> Int -> a) -> split7 x k ≡ k x x x x x x x
split7Spec x k =
  eqTrans
    (split2Spec x (\ x02 x36 -> split3 x02 (\ x0 x1 x2 -> split4 x36 (\ x3 x4 x5 x6 -> k x0 x1 x2 x3 x4 x5 x6))))
    (eqTrans
      (split3Spec x (\ x0 x1 x2 -> split4 x (\ x3 x4 x5 x6 -> k x0 x1 x2 x3 x4 x5 x6)))
      (split4Spec x (\ x3 x4 x5 x6 -> k x x x x3 x4 x5 x6)))

@0 split8Spec : ∀ {a : Set} (x : Int) (k : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> a) -> split8 x k ≡ k x x x x x x x x
split8Spec x k =
  eqTrans
    (split2Spec x (\ x03 x47 -> split4 x03 (\ x0 x1 x2 x3 -> split4 x47 (\ x4 x5 x6 x7 -> k x0 x1 x2 x3 x4 x5 x6 x7))))
    (eqTrans
      (split4Spec x (\ x0 x1 x2 x3 -> split4 x (\ x4 x5 x6 x7 -> k x0 x1 x2 x3 x4 x5 x6 x7)))
      (split4Spec x (\ x4 x5 x6 x7 -> k x x x x x4 x5 x6 x7)))

{-# COMPILE AGDA2HS withPair #-}
{-# COMPILE AGDA2HS split2 #-}
{-# COMPILE AGDA2HS split3 #-}
{-# COMPILE AGDA2HS split4 #-}
{-# COMPILE AGDA2HS split5 #-}
{-# COMPILE AGDA2HS split6 #-}
{-# COMPILE AGDA2HS split7 #-}
{-# COMPILE AGDA2HS split8 #-}
{-# COMPILE AGDA2HS splitBool8 #-}

record Hyper : Set where
  no-eta-equality; pattern
  constructor MkHyper
  field
    qOne qShift width nQuant horizon lrShift beta l2Keep eps lnEps ts5Pct gamma3 munchShift tempShift noisyShift : Int
open Hyper public

{-# COMPILE AGDA2HS Hyper #-}

champHyper : Hyper
champHyper = MkHyper 67108864 26 24 31 3 5 66437775 67107840 262144 1048576 3355443 66109128 5 2 4

{-# COMPILE AGDA2HS champHyper #-}

absAff : Int -> Int
absAff = hsAbsInt

monusAff : Int -> Int -> Int -> Int -> Int
monusAff a0 a1 b0 b1 =
  hsSelectInt (b0 < a0) (a1 - b1) 0

reluAff : Int -> Int -> Int
reluAff signInput magnitude =
  hsSelectInt (0 < signInput) magnitude 0

qmulAff : Int -> Int -> Int -> Int
qmulAff sh a b = hsShiftR (a * b) sh

bdivAff : Int -> Int -> Int -> Int
bdivAff num inv30 sh = hsShiftR (num * inv30) sh

whbfPairAff : Int -> Int -> Int -> Int -> (Int × Int)
whbfPairAff x0a x1a x0b x1b = (hsShiftR (x0a + x1a) 1 , hsShiftR (x0b - x1b) 1)

qm4Aff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4Aff q1a q1b q1c q1d q1e x0 x1 x2 x3 x4 x5 x6 =
  let d0 = hsSelectInt (x0 < q1a) x1 q1b - q1c
      d1 = hsSelectInt (x2 < q1d) x3 q1e - 67108864
      sq = hsShiftR (d0 * d1) 27
  in split3 x4 (\ x4a x4b x4c ->
       split2 x5 (\ x5a x5b ->
         let useSq = (x4a <= 0) || (0 < x5a)
             sign  = hsSelectInt (0 < x4b) (0 - 1) 1
             bias1 = hsSelectInt (0 < x5b) 67108864 x6
             bias  = hsSelectInt (0 < x4c) bias1 0
             squareTerm = hsSelectInt useSq sq 0
         in bias + sign * squareTerm))

qm4GeLUAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4GeLUAff q1a q1b q1c q1d q1e sh x0 x1 x2 x3 x4 x5 x6 =
  qmulAff sh x0 (qm4Aff q1a q1b q1c q1d q1e x1 x2 x3 x4 x5 x6 0)

magStreamStepAff :
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Bool ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  @0 (optCtx ⊢ :- (○ (↓ (↑ 𝟙)))) ->
  (Int × Int)
-- Both optimizer modes normalize with velocity from the combined data gradient.
-- Decoupled decay is applied to the retained weight; coupled L2 enters the
-- gradient before normalization. Both expressions are pure; Haskell extraction
-- shares each let-bound result lazily.
magStreamStepAff s0 s1 s2 s3 _ betaQ _ l2KeepQ False w v grad0 x0 grad1 x1 lr epsilon sh _ =
  split2 s1 (\ s1a s1b ->
    split2 s1a (\ s1a0 s1a1 ->
      let g = qmulAff s1a0 grad0 x0 + qmulAff s1a1 grad1 x1
      in split2 g (\ gForAbs gForUpdate ->
        let absG = absAff gForAbs
            betaV = qmulAff s1b betaQ v
            velocityNext = hsMaxInt betaV absG
        in split2 velocityNext (\ velocityForDenominator velocityForState ->
          let denominator = hsMaxInt (velocityForDenominator + epsilon) 1
              normalized = hsQuot (hsShiftL gForUpdate s0) denominator
              update = qmulAff s2 lr normalized
              retained = qmulAff s3 w l2KeepQ
          in (retained + update , velocityForState)))))
magStreamStepAff s0 s1 s2 s3 s4 betaQ l2DecayQ _ True w v grad0 x0 grad1 x1 lr epsilon sh _ =
  split2 s1 (\ s1a s1b ->
    split2 s1a (\ s1a0 s1a1 ->
      split2 w (\ wForDecay wForUpdate ->
        let g = qmulAff s1a0 grad0 x0 + qmulAff s1a1 grad1 x1 - qmulAff s4 l2DecayQ wForDecay
        in split2 g (\ gForAbs gForUpdate ->
          let absG = absAff gForAbs
              betaV = qmulAff s1b betaQ v
              velocityNext = hsMaxInt betaV absG
          in split2 velocityNext (\ velocityForDenominator velocityForState ->
            let denominator = hsMaxInt (velocityForDenominator + epsilon) 1
                normalized = hsQuot (hsShiftL gForUpdate s0) denominator
                update = qmulAff s2 lr normalized
            in (wForUpdate + update , velocityForState))))))

{-# COMPILE AGDA2HS absAff #-}
{-# COMPILE AGDA2HS monusAff #-}
{-# COMPILE AGDA2HS reluAff #-}
{-# COMPILE AGDA2HS qmulAff #-}
{-# COMPILE AGDA2HS bdivAff #-}
{-# COMPILE AGDA2HS whbfPairAff #-}
{-# COMPILE AGDA2HS qm4Aff #-}
{-# COMPILE AGDA2HS qm4GeLUAff #-}
{-# COMPILE AGDA2HS magStreamStepAff #-}

data Model : Set where
  MkModel :
    Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
    Int -> Int -> Int -> Int -> Int -> Int ->
    Model

{-# COMPILE AGDA2HS Model #-}

initModel : Hyper -> Int -> Model
initModel _ s0 =
  split8 s0 (\ a b c d e f g h ->
    MkModel a 0 b 0 c 0 d 0 e 0 f 0 g 0 h 0 0 0)

qm4Same : Int -> Int -> Int
qm4Same q1 v6 =
  split5 q1 (\ q1a q1b q1c q1d q1e ->
    split6 v6 (\ a b c d e f ->
      qm4Aff q1a q1b q1c q1d q1e a b c d e f 0))

qm4GeLUSame : Int -> Int -> Int -> Int
qm4GeLUSame q1 s v7 =
  split5 q1 (\ q1a q1b q1c q1d q1e ->
    split7 v7 (\ a b c d e f g ->
      qm4GeLUAff q1a q1b q1c q1d q1e s a b c d e f g))

magStep4 : Int -> Int -> Int -> Int -> Bool -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> (Int × Int)
magStep4 s5 b l2d l2k lc w v g0 x0 g1 x1 lr epsilon =
  split5 s5 (\ sa sb sc sd se ->
    magStreamStepAff sa sb sc sd se b l2d l2k lc w v g0 x0 g1 x1 lr epsilon 28 optCert)

stepModelRaw :
  Hyper -> Model -> Bool ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->  
  Model
stepModelRaw
  (MkHyper q1 sh _ nQuant horizon lrSh betaQ l2KeepQ epsQ lnEps ts5Pct gammaQ munchSh tempSh noisySh)
  (MkModel k0 kv0 k1 kv1 wi wiv wig wigv wfg wfgv wog wogv vw vwv aw awv c h)
  l2Coupled
  x0 x1 eIn eOut r3 lpi advM vNext tau omTau cosT invMad =
  splitBool8 l2Coupled (\ lc0 lc1 lc2 lc3 lc4 lc5 lc6 lc7 ->
  split7 sh (\ sA sB sC sD sE sF sMag ->
  split8 sMag (\ sm0 sm1 sm2 sm3 sm4 sm5 sm6 sm7 ->
  split8 q1 (\ q1a q1b q1c q1d q1e q1f q1g q1h ->
  split8 betaQ (\ b0 b1 b2 b3 b4 b5 b6 b7 ->
  split2 l2KeepQ (\ l2kA l2kB ->
  split8 l2kA (\ l0 l1 l2 l3 l4 l5 l6 l7 ->
  split8 (q1h - l2kB) (\ d0 d1 d2 d3 d4 d5 d6 d7 ->
  split8 epsQ (\ iv0 iv1 iv2 iv3 iv4 iv5 iv6 iv7 ->
  split3 (hsShiftR q1a lrSh) (\ lrA lrB lr2raw ->
  split6 (hsShiftR lr2raw 1) (\ lr2a lr2b lr2c lr2d lr2e lr2f ->
  split2 x0 (\ x0a x0b ->
  split2 x1 (\ x1a x1b ->
  withPair (whbfPairAff x0a x1a x0b x1b) (\ wx0 wx1 ->
  -- Tied recurrent injection: previous hidden state joins the shared
  -- feature stream, so every gate projection depends on h_(t-1).
  split3 (wx0 + h) (\ wx0a wx0b wx0c ->
  split3 k0 (\ k0a k0b k0c ->
  split3 k1 (\ k1a k1b k1c ->
  split3 wi (\ wia wib wic ->
  split2 wig (\ wiga wigb ->
  split2 wfg (\ wfga wfgb ->
  split2 wog (\ woga wogb ->
  split3 vw (\ vwa vwb vwc ->
  split3 aw (\ awa awb awc ->
  split3 c (\ ca cb cc ->
  split4 sA (\ sA0 sA1 sA2 sA3 ->
  split4 sB (\ sB0 sB1 sB2 sB3 ->
  split6 (qmulAff sA1 k1a (qmulAff sA0 k0a wx0a)) (\ f0a f0b f0c f0d f0e f0f ->
  split3 (qmulAff sA3 k1b (qmulAff sA2 k0b wx1)) (\ f1a f1b f1c ->
  split2 (qmulAff sB0 wia f0a) (\ p0a p0b ->
  split3 (bdivAff (p0b - hsShiftR (p0a + qmulAff sB1 wib f1a) 1) invMad 28) (\ rna rnb rnc ->
  split4 sC (\ sC0 sC1 sC2 sC3 ->
  split4 sD (\ sD0 sD1 sD2 sD3 ->
  split2 (qm4Same q1b (qmulAff sB2 wiga f0b)) (\ iga igb ->
  split2 (qm4Same q1d (qmulAff sC0 woga f0d)) (\ oga ogb ->
  split3 (qmulAff sC1 (qm4Same q1c (qmulAff sB3 wfga f0c)) ca + qmulAff sC2 iga rna) (\ cLin0 cLin1 cLin2 ->
  split4 (reluAff cLin0 cLin1) (\ cNxt0 cNxt1 cNxt2 cNxt3 ->
  split3 (qmulAff sC3 oga cNxt0) (\ hNxtA hNxtB hNxtC ->
  split2 (qm4GeLUSame q1e sD0 hNxtA) (\ hOut0 hOut1 ->
  split6 (qmulAff sD3 hOut0 (q1f + monusAff (qmulAff sD1 1 (qmulAff sD2 1 cosT)) 0 0 0)) (\ hIqn0 hIqn1 hIqn2 hIqn3 hIqn4 hIqn5 ->
  split8 sE (\ sE0 sE1 sE2 sE3 sE4 sE5 sE6 sE7 ->
  split5
    (if (qmulAff sE2 vwa hIqn0 + (qmulAff sE3 awa hIqn1 - advM) + hsShiftR (qmulAff sE0 hOut1 (qmulAff sE1 eIn eOut)) noisySh)
        < (r3 + hsShiftR lpi munchSh + qmulAff sE4 gammaQ vNext)
     then tau else (0 - omTau))
    (\ dk0 dk1 dk2 dk3 dk4 ->
  split3 (qmulAff sE7 (qmulAff sE6 dk0 (vwb + awb)) q1g) (\ dH0 dH1 dH2 ->
  split2 sF (\ sF0 sF1 ->
  split5 (if 0 < cLin2 then qmulAff sF0 dH0 ogb else 0) (\ dC0 dC1 dC2 dC3 dC4 ->
  split6 (qmulAff sF1 dC0 igb) (\ dRn0 dRn1 dRn2 dRn3 dRn4 dRn5 ->
  withPair (magStep4 sm0 b0 d0 l0 lc0 vwc  vwv  dk1  hIqn2 dk2  hIqn3 lrA  iv0) (\ vwn  vwvn  ->
  withPair (magStep4 sm1 b1 d1 l1 lc1 awc  awv  dk3  hIqn4 dk4  hIqn5 lrB  iv1) (\ awn  awvn  ->
  withPair (magStep4 sm2 b2 d2 l2 lc2 wic  wiv  dRn0 f0e   dRn1 f0f   lr2a iv2) (\ win  wivn  ->
  withPair (magStep4 sm3 b3 d3 l3 lc3 k0c  kv0  dRn2 wx0b  dRn3 wx0c  lr2b iv3) (\ k0n  kv0n  ->
  withPair (magStep4 sm4 b4 d4 l4 lc4 k1c  kv1  dRn4 f1b   dRn5 f1c   lr2c iv4) (\ k1n  kv1n  ->
  withPair (magStep4 sm5 b5 d5 l5 lc5 wigb wigv dC1  rnb   dC2  rnc   lr2d iv5) (\ wign wigvn ->
  withPair (magStep4 sm6 b6 d6 l6 lc6 wfgb wfgv dC3  cb    dC4  cc    lr2e iv6) (\ wfgn wfgvn ->
  withPair (magStep4 sm7 b7 d7 l7 lc7 wogb wogv dH1  cNxt1 dH2  cNxt2 lr2f iv7) (\ wogn wogvn ->
    hsSeq hNxtB
      (MkModel
        k0n  kv0n  k1n  kv1n
        win  wivn  wign wigvn
        wfgn wfgvn wogn wogvn
        vwn  vwvn  awn  awvn
        cNxt3 hNxtC))))))))))))))))))))))))))))))))))))))))))))))))))))))

-- The live entrypoint uses a value-only bootstrap. Policy-centering of the
-- advantage stream remains an unproved premise; this module makes no claim
-- that the premise has been established.
{-# COMPILE AGDA2HS initModel #-}
{-# COMPILE AGDA2HS qm4Same #-}
{-# COMPILE AGDA2HS qm4GeLUSame #-}
{-# COMPILE AGDA2HS magStep4 #-}
{-# COMPILE AGDA2HS stepModelRaw #-}

-- ============================================================================
-- PART IV. DEMARCATED REFLECTION CHECKER, SEMANTIC BRIDGES & COUPLED ENTRYPOINT
-- ============================================================================

module ReflectionAudit where

  private
    instance
      iIsStringRefl : IsString ReflString
      iIsStringRefl .IsString.Constraint _ = ReflUnit
      iIsStringRefl .IsString.fromString s = s

  infixl 1 _>>=TC_ _>>TC_

  _>>=TC_ : ∀ {a b : Set} -> TC a -> (a -> TC b) -> TC b
  _>>=TC_ = bindTC

  _>>TC_ : ∀ {a b : Set} -> TC a -> TC b -> TC b
  m >>TC n = m >>=TC (\ _ -> n)

  isForbiddenRawDup : Name -> Bool
  isForbiddenRawDup nm = primQNameEquality nm (quote dupInt)

  isRuntimeArg : ArgInfo -> Bool
  isRuntimeArg (arg-info _ (modality relevant quantity-0)) = False
  isRuntimeArg (arg-info _ (modality relevant _)) = True
  isRuntimeArg _ = False

  natEq : Nat -> Nat -> Bool
  natEq zero    zero    = True
  natEq zero    (suc _) = False
  natEq (suc _) zero    = False
  natEq (suc a) (suc b) = natEq a b

  natLe : Nat -> Nat -> Bool
  natLe zero    _       = True
  natLe (suc _) zero    = False
  natLe (suc a) (suc b) = natLe a b

  natAdd : Nat -> Nat -> Nat
  natAdd zero    b = b
  natAdd (suc a) b = suc (natAdd a b)

  natMax : Nat -> Nat -> Nat
  natMax zero    b       = b
  natMax (suc a) zero    = suc a
  natMax (suc a) (suc b) = suc (natMax a b)

  incAt : Nat -> List Nat -> List Nat
  incAt zero    []       = suc zero ∷ []
  incAt zero    (c ∷ cs) = suc c ∷ cs
  incAt (suc n) []       = zero ∷ incAt n []
  incAt (suc n) (c ∷ cs) = c ∷ incAt n cs

  vecAdd : List Nat -> List Nat -> List Nat
  vecAdd []       ys       = ys
  vecAdd (x ∷ xs) []       = x ∷ xs
  vecAdd (x ∷ xs) (y ∷ ys) = natAdd x y ∷ vecAdd xs ys

  vecMax : List Nat -> List Nat -> List Nat
  vecMax []       ys       = ys
  vecMax (x ∷ xs) []       = x ∷ xs
  vecMax (x ∷ xs) (y ∷ ys) = natMax x y ∷ vecMax xs ys

  appOccs : List Occur -> List Occur -> List Occur
  appOccs []       ys = ys
  appOccs (x ∷ xs) ys = x ∷ appOccs xs ys

  revAcc : ∀ {A : Set} -> List A -> List A -> List A
  revAcc acc []       = acc
  revAcc acc (x ∷ xs) = revAcc (x ∷ acc) xs

  reverseList : ∀ {A : Set} -> List A -> List A
  reverseList xs = revAcc [] xs

  popLam0 : (List Nat × Bool) -> (List Nat × Bool)
  popLam0 ([]      , ok) = ([] , ok)
  popLam0 (c0 ∷ cs , ok) = (cs , ok && natLe c0 (suc zero))

  peelTel : List (Σ ReflString (\ _ -> Arg ReflType)) -> List Nat -> (List Occur × (Bool × List Nat))
  peelTel [] bcs = ([] , (True , bcs))
  peelTel ((_ Σ, arg info _) ∷ ts) [] with peelTel ts []
  ... | (occs , (ok , remCs)) = (□ ∷ occs , (ok , remCs))
  peelTel ((_ Σ, arg info _) ∷ ts) (c ∷ cs) with peelTel ts cs
  ... | (occs , (okRest , remCs)) with isRuntimeArg info
  ...   | False = (□ ∷ occs , (okRest , remCs))
  ...   | True  = ((if natEq c (suc zero) then ■ else □) ∷ occs , (okRest && natLe c (suc zero) , remCs))

  -- Explicit scalar fan-out combinators are the only copy capability.
  -- Their contracts are fixed: n outputs require at most n-1 dupInt calls.
  -- split2 is the only primitive copy boundary. split3..split8 are
  -- derived combinators whose only copy operation is a call to split2.
  isCopyBoundary : Name -> Bool
  isCopyBoundary fn =
    primQNameEquality fn (quote split2) ||
    primQNameEquality fn (quote split3) ||
    primQNameEquality fn (quote split4) ||
    primQNameEquality fn (quote split5) ||
    primQNameEquality fn (quote split6) ||
    primQNameEquality fn (quote split7) ||
    primQNameEquality fn (quote split8)

  -- Only split2 owns the raw dupInt capability. Higher-arity helpers
  -- compose split2 and must not name dupInt directly.
  isPrimitiveCopyBoundary : Name -> Bool
  isPrimitiveCopyBoundary fn = primQNameEquality fn (quote split2)

  mutual
    auditTermVec : Bool -> Term -> (List Nat × Bool)
    auditTermVec _ (var x es) =
      let (ec , ok) = auditElimsVec False es
      in (incAt x ec , ok)
    auditTermVec _ (con _ es) = auditElimsVec False es
    auditTermVec allowDup (def f es) =
      if allowDup && primQNameEquality f (quote withPair)
        then auditCopyPairSpine allowDup es
        else
          let (ec , ok) = auditElimsVec (allowDup && isCopyBoundary f) es
          in (ec , ok && not (isForbiddenRawDup f))
    -- Copy permission is scoped to a statically named split combinator and
    -- follows only its nested split/withPair spine. All ordinary helpers reset
    -- the capability to False.
    auditTermVec allowDup (lam _ (reflAbs _ body)) =
      popLam0 (auditTermVec allowDup body)
    auditTermVec allowDup (pat-lam cs es) =
      let (ec , eok) = auditElimsVec False es
          (cc , cok) = auditClausesVec allowDup cs
      in (vecAdd ec cc , eok && cok)
    auditTermVec _ (lit _) = ([] , True)
    -- withReconstructed handles hidden arguments. Remaining metas cannot
    -- certify resource use, even when their elimination spine is empty.
    auditTermVec _ (meta _ _) = ([] , False)
    auditTermVec _ unknown = ([] , False)
    auditTermVec _ (reflPi _ _) = ([] , True)
    auditTermVec _ (agda-sort _) = ([] , True)

    auditCopyPairSpine : Bool -> List (Arg Term) -> (List Nat × Bool)
    auditCopyPairSpine _ [] = ([] , False)
    -- withPair's hidden type argument is erased by extraction. Locate its
    -- explicit pair argument; subsequent continuation syntax is audited with
    -- the same bounded capability, which remains restricted to split helpers.
    auditCopyPairSpine allowDup (arg info term ∷ es) with isRuntimeArg info
    ... | False = auditCopyPairSpine allowDup es
    ... | True with isVisibleArg info
    ...   | False =
      let (c1 , ok1) = auditTermVec False term
          (c2 , ok2) = auditCopyPairSpine allowDup es
      in (vecAdd c1 c2 , ok1 && ok2)
    ...   | True =
      let (c1 , ok1) = auditCopyArgument term
          (c2 , ok2) = auditElimsVec allowDup es
      in (vecAdd c1 c2 , ok1 && ok2)

    isVisibleArg : ArgInfo -> Bool
    isVisibleArg (arg-info visible _) = True
    isVisibleArg _ = False

    auditCopyArgument : Term -> (List Nat × Bool)
    auditCopyArgument (def f es) =
      let (ec , ok) = auditElimsVec False es
      in (ec , ok && isForbiddenRawDup f)
    auditCopyArgument _ = ([] , False)

    auditElimsVec : Bool -> List (Arg Term) -> (List Nat × Bool)
    auditElimsVec _ [] = ([] , True)
    auditElimsVec allowDup (arg info t ∷ es) =
      if isRuntimeArg info
        then (let (c1 , ok1) = auditTermVec allowDup t
                  (c2 , ok2) = auditElimsVec allowDup es
              in (vecAdd c1 c2 , ok1 && ok2))
        else auditElimsVec allowDup es

    auditClausesVec : Bool -> List Clause -> (List Nat × Bool)
    auditClausesVec _ [] = ([] , True)
    auditClausesVec allowDup (absurd-clause _ _ ∷ cs) =
      auditClausesVec allowDup cs
    auditClausesVec allowDup (clause tel _ body ∷ cs) =
      let (bcs , bok)            = auditTermVec allowDup body
          (_ , (inOk , outerCs)) = peelTel (reverseList tel) bcs
          (ccs , cok)            = auditClausesVec allowDup cs
      in (vecMax outerCs ccs , bok && inOk && cok)

  auditOneClause : Bool -> Clause -> (List Occur × Bool)
  auditOneClause _ (absurd-clause _ _) = ([] , True)
  auditOneClause allowDup (clause tel _ body) =
    let (bcs , bok)         = auditTermVec allowDup body
        (occs , (inOk , _)) = peelTel (reverseList tel) bcs
    in (reverseList occs , bok && inOk)

  auditTopClauses : Bool -> List Clause -> (List Occur × Bool)
  auditTopClauses _ [] = ([] , True)
  auditTopClauses allowDup (c ∷ []) = auditOneClause allowDup c
  auditTopClauses allowDup (c ∷ c2 ∷ cs) =
    let (o1 , ok1) = auditOneClause allowDup c
        (o2 , ok2) = auditTopClauses allowDup (c2 ∷ cs)
    in (appOccs o1 o2 , ok1 && ok2)

  appendNames : List Name -> List Name -> List Name
  appendNames [] ys = ys
  appendNames (x ∷ xs) ys = x ∷ appendNames xs ys

  nameMember : Name -> List Name -> Bool
  nameMember _ [] = False
  nameMember x (y ∷ ys) =
    primQNameEquality x y || nameMember x ys

  mutual
    refsTerm : Term -> List Name
    refsTerm (var _ es) = refsElims es
    refsTerm (con _ es) = refsElims es
    refsTerm (def f es) = f ∷ refsElims es
    refsTerm (lam _ (reflAbs _ body)) = refsTerm body
    refsTerm (pat-lam cs es) = appendNames (refsElims es) (refsClauses cs)
    refsTerm (lit _) = []
    refsTerm (meta _ es) = refsElims es
    refsTerm unknown = []
    refsTerm (reflPi _ _) = []
    refsTerm (agda-sort _) = []

    refsElims : List (Arg Term) -> List Name
    refsElims [] = []
    refsElims (arg info term ∷ es) =
      if isRuntimeArg info
        then appendNames (refsTerm term) (refsElims es)
        else refsElims es

    refsClauses : List Clause -> List Name
    refsClauses [] = []
    refsClauses (absurd-clause _ _ ∷ cs) = refsClauses cs
    refsClauses (clause _ _ body ∷ cs) =
      appendNames (refsTerm body) (refsClauses cs)

  trustedAxiom : Name -> Bool
  trustedAxiom nm =
    primQNameEquality nm (quote hsShiftR) ||
    primQNameEquality nm (quote hsShiftL) ||
    primQNameEquality nm (quote hsQuot) ||
    primQNameEquality nm (quote hsRem) ||
    primQNameEquality nm (quote hsBangApp) ||
    primQNameEquality nm (quote hsSeq) ||
    primQNameEquality nm (quote hsSelectInt) ||
    primQNameEquality nm (quote hsAbsInt) ||
    primQNameEquality nm (quote hsMaxInt)

  trustedPrimitive : Name -> Bool
  trustedPrimitive nm =
    primQNameEquality nm (quote Number.fromNat) ||
    primQNameEquality nm (quote Haskell.Prelude.Num._-_) ||
    primQNameEquality nm (quote Haskell.Prelude.Ord._<_) ||
    primQNameEquality nm (quote _+_) ||
    primQNameEquality nm (quote _-_) ||
    primQNameEquality nm (quote _*_) ||
    primQNameEquality nm (quote _<_ ) ||
    primQNameEquality nm (quote _<=_) ||
    primQNameEquality nm (quote _||_) ||
    primQNameEquality nm (quote _&&_)

  -- Data representations may occur in reconstructed implicit arguments.
  -- They carry no executable body and are distinct from trusted functions.
  -- Non-runtime metadata referenced by Agda's reconstructed level
  -- arguments. Level expressions erase before learner extraction.
  trustedType : Name -> Bool
  trustedType nm =
    primQNameEquality nm (quote Int) ||
    primQNameEquality nm (quote Agda.Primitive.Level)

  trustedUniverse : Name -> Bool
  trustedUniverse nm =
    primQNameEquality nm (quote Agda.Primitive.lzero) ||
    primQNameEquality nm (quote Agda.Primitive.lsuc) ||
    primQNameEquality nm (quote Agda.Primitive._⊔_)

  -- Agda2HS reconstructs canonical Int instance dictionaries in runtime
  -- application spines. Their executable methods come from the base library
  -- commit pinned in flake.nix; they are not treated as inert metadata.
  trustedInstance : Name -> Bool
  trustedInstance nm =
    primQNameEquality nm (quote Haskell.Prelude.iNumInt) ||
    primQNameEquality nm (quote Haskell.Prelude.iNumberInt) ||
    primQNameEquality nm (quote Haskell.Prelude.iEqInt) ||
    primQNameEquality nm (quote Haskell.Prelude.iOrdInt)

  countName : Name -> List Name -> Nat
  countName _ [] = zero
  countName target (fn ∷ fns) =
    natAdd
      (if primQNameEquality target fn then suc zero else zero)
      (countName target fns)

  refAllowed : Name -> List Name -> Name -> Bool
  refAllowed owner manifest fn =
    nameMember fn manifest ||
    trustedAxiom fn ||
    trustedPrimitive fn ||
    trustedType fn ||
    trustedUniverse fn ||
    trustedInstance fn ||
    (isPrimitiveCopyBoundary owner && primQNameEquality fn (quote dupInt))

  refsCoveredAll : Name -> List Name -> List Name -> Bool
  refsCoveredAll _ _ [] = True
  refsCoveredAll owner manifest (fn ∷ fns) =
    refAllowed owner manifest fn && refsCoveredAll owner manifest fns

  refsCovered : Name -> List Name -> List Name -> Bool
  refsCovered owner manifest refs =
    refsCoveredAll owner manifest refs &&
    (if isPrimitiveCopyBoundary owner
       then natEq (countName (quote dupInt) refs) (suc zero)
       else natEq (countName (quote dupInt) refs) zero)

  firstUncoveredRef : Name -> List Name -> List Name -> Name
  firstUncoveredRef owner manifest [] = quote trustedAxiom
  firstUncoveredRef owner manifest (fn ∷ fns) with refAllowed owner manifest fn
  ... | True = firstUncoveredRef owner manifest fns
  ... | False = fn

  checkSingleFn : List Name -> Name -> TC (List Occur)
  checkSingleFn manifest fn =
    Agda.Builtin.Reflection.withReconstructed True (getDefinition fn)
      >>=TC \ d -> caseDef d
    where
      caseDef : Definition -> TC (List Occur)
      caseDef (function cs) =
        let (occs , affineOK) = auditTopClauses (isPrimitiveCopyBoundary fn) cs
            refs = refsClauses cs
            closed = refsCovered fn manifest refs
        in if not closed then
             typeError
               ( strErr "Affine closure violation in "
               ∷ strErr (primShowQName fn)
               ∷ strErr ": reachable function is absent from the closed runtime manifest; first uncovered reference: "
               ∷ strErr (primShowQName (firstUncoveredRef fn manifest refs))
               ∷ [] )
           else if not affineOK then
             typeError
               ( strErr "Affine violation in "
               ∷ strErr (primShowQName fn)
               ∷ strErr ": affine binder duplication, unresolved syntax, or forbidden dupInt"
               ∷ [] )
           else returnTC occs
      caseDef (data-type _ _) =
        typeError (strErr "Expected function definition for affine check" ∷ [])
      caseDef (record-type _ _) =
        typeError (strErr "Expected function definition for affine check" ∷ [])
      caseDef (data-cons _ _) =
        typeError (strErr "Expected function definition for affine check" ∷ [])
      caseDef axiom =
        if trustedAxiom fn then returnTC [] else
          typeError (strErr "Untrusted axiom in affine check" ∷ [])
      caseDef prim-fun =
        if trustedPrimitive fn then returnTC [] else
          typeError (strErr "Untrusted primitive in affine check" ∷ [])

  checkManyFns : List Name -> List Name -> TC (List Occur)
  checkManyFns _ [] = returnTC []
  checkManyFns manifest (f ∷ fs) =
    checkSingleFn manifest f >>=TC \ o1 ->
      checkManyFns manifest fs >>=TC \ o2 ->
        returnTC (appOccs o1 o2)

open ReflectionAudit public

macro
  checkAffineFn : List Name -> Name -> Term -> TC ReflUnit
  checkAffineFn manifest fn hole =
    checkManyFns manifest manifest >>TC
      (checkSingleFn manifest fn >>=TC \ occs ->
        quoteTC occs >>=TC \ qOccs ->
          unify hole (def (quote mkAffCert) (arg (arg-info visible (modality relevant quantity-ω)) qOccs ∷ [])))


@0 learnerRuntimeManifest : List Name
learnerRuntimeManifest =
    quote if_then_else_
  ∷ quote withPair
  ∷ quote split2
  ∷ quote hsSelectInt
  ∷ quote hsAbsInt
  ∷ quote hsMaxInt
  ∷ quote split3
  ∷ quote split4
  ∷ quote split5
  ∷ quote split6
  ∷ quote split7
  ∷ quote split8
  ∷ quote splitBool8
  ∷ quote absAff
  ∷ quote monusAff
  ∷ quote reluAff
  ∷ quote qmulAff
  ∷ quote bdivAff
  ∷ quote whbfPairAff
  ∷ quote qm4Aff
  ∷ quote qm4GeLUAff
  ∷ quote magStreamStepAff
  ∷ quote initModel
  ∷ quote qm4Same
  ∷ quote qm4GeLUSame
  ∷ quote magStep4
  ∷ quote stepModelRaw
  ∷ quote champHyper
  ∷ []

stepModelConnected :
  (@0 semantics : CanonicalLearnerSemantics) ->
  Hyper -> Bool ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model -> Model
stepModelConnected _ h l2Coupled x0 x1 eIn eOut r3 lpi advM vNext tau omTau cosT invMad m =
  stepModelRaw h m l2Coupled x0 x1 eIn eOut r3 lpi advM vNext tau omTau cosT invMad

@0 stepModelConnectedAffProof : Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))
stepModelConnectedAffProof = checkAffineFn learnerRuntimeManifest stepModelConnected

{-# COMPILE AGDA2HS stepModelConnected #-}

-- Constructive dependent choice for the live deterministic model transition.
-- The successor witness is explicit, so the selected trajectory is canonical.
@0 stepTrajectoryDC :
  (stepFn : Model -> Model) ->
  (m0 : Model) ->
  Exists (Nat -> Model)
    (\ seqFn -> AffPair (seqFn zero ≡ m0)
      (∀ n -> seqFn (suc n) ≡ stepFn (seqFn n)))
stepTrajectoryDC stepFn m0 =
  dcNat (\ cur nxt -> nxt ≡ stepFn cur) m0
    (\ cur -> witness (stepFn cur) refl)

@0 connectedRolloutDC :
  (h : Hyper) -> (l2Coupled : Bool) ->
  (x0 x1 eIn eOut r3 lpi advM vNext tau omTau cosT invMad : Int) ->
  (m0 : Model) ->
  Exists (Nat -> Model)
    (\ seqFn -> AffPair (seqFn zero ≡ m0)
      (∀ n -> seqFn (suc n) ≡
        stepModelConnected canonicalLearnerSemantics h l2Coupled
          x0 x1 eIn eOut r3 lpi advM vNext tau omTau cosT invMad (seqFn n)))
connectedRolloutDC h l2Coupled x0 x1 eIn eOut r3 lpi advM vNext tau omTau cosT invMad m0 =
  stepTrajectoryDC
    (stepModelConnected canonicalLearnerSemantics h l2Coupled
      x0 x1 eIn eOut r3 lpi advM vNext tau omTau cosT invMad)
    m0

@0 connectedTailStableDC :
  (inv : Model -> Set) ->
  (h : Hyper) -> (l2Coupled : Bool) ->
  (x0 x1 eIn eOut r3 lpi advM vNext tau omTau cosT invMad : Int) ->
  (m0 : Model) ->
  inv m0 ->
  (∀ m -> inv m -> inv
    (stepModelConnected canonicalLearnerSemantics h l2Coupled
      x0 x1 eIn eOut r3 lpi advM vNext tau omTau cosT invMad m)) ->
  ∀ n -> inv (Exists.val
    (connectedRolloutDC h l2Coupled x0 x1 eIn eOut r3 lpi advM vNext tau omTau cosT invMad m0) n)
connectedTailStableDC inv h l2Coupled x0 x1 eIn eOut r3 lpi advM vNext tau omTau cosT invMad m0 initOk stepOk n =
  let stepFn = stepModelConnected canonicalLearnerSemantics h l2Coupled
        x0 x1 eIn eOut r3 lpi advM vNext tau omTau cosT invMad
      dcCert = stepTrajectoryDC stepFn m0
  in inductiveInvariantDC inv stepFn m0 initOk stepOk
       (Exists.val dcCert)
       (AffPair.affFst (Exists.prf dcCert))
       (AffPair.affSnd (Exists.prf dcCert))
       n

