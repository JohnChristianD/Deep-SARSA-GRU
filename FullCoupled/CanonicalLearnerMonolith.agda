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

  @0 dupIntSpec : ∀ x -> dupInt x ≡ (x , x)

{-# COMPILE AGDA2HS hsShiftR  existing-class #-}
{-# COMPILE AGDA2HS hsShiftL  existing-class #-}
{-# COMPILE AGDA2HS hsQuot    existing-class #-}
{-# COMPILE AGDA2HS hsRem     existing-class #-}
{-# COMPILE AGDA2HS hsBangApp existing-class #-}
{-# COMPILE AGDA2HS hsSeq     existing-class #-}
{-# COMPILE AGDA2HS dupInt    existing-class #-}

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

  data StepRes : Set where
    halt : Int -> StepRes
    loop : StepRes

  -- Positive intensional Synthetic CT (consistent in Intensional MLTT + Axiom K without FunExt/LEM)
  postulate
    @0 qStep    : Int -> Int -> Int -> StepRes
    @0 qSmn     : Int -> Int -> Int
    @0 qPair    : Int -> Int -> Int
    @0 qStepSmn : ∀ e idx x s -> qStep (qSmn e idx) x s ≡ qStep e (qPair idx x) s
    @0 canonCT  : ∀ (f : Int -> Int) ->
                  Exists Int (\ e -> ∀ x -> Exists Int (\ s -> qStep e x s ≡ halt (f x)))
  {-# REWRITE qStepSmn #-}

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

  data LeNat : Nat -> Nat -> Set where
    zLe : ∀ {n} -> LeNat zero n
    sLe : ∀ {m n} -> LeNat m n -> LeNat (suc m) (suc n)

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

-- ============================================================================
-- PART III. EXECUTABLE AFFINE NEURAL NETWORK & COMBINATOR KERNELS (AGDA2HS)
--   * Strictly Affine Linear Splitting & Endomorphism Monoid
--   * V80 #01 HyperParameters & 18-Field State (IQN 3-step ESARSA, lamda = 0)
--   * StreamingOptimizer L2 De/Coupling (coupled inside max_v vs decoupled)
--   * Bounded Markov & Bellman Selection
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

splitBool2 : ∀ {a : Set} -> Bool -> (Bool -> Bool -> a) -> a
splitBool2 False k = k False False
splitBool2 True  k = k True True

splitBool4 : ∀ {a : Set} -> Bool -> (Bool -> Bool -> Bool -> Bool -> a) -> a
splitBool4 False k = k False False False False
splitBool4 True  k = k True True True True

splitBool8 : ∀ {a : Set} -> Bool -> (Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> a) -> a
splitBool8 False k = k False False False False False False False False
splitBool8 True  k = k True True True True True True True True

memptyEndo : ∀ {a : Set} -> a -> a
memptyEndo = id

mappendEndo : ∀ {a : Set} -> (a -> a) -> (a -> a) -> a -> a
mappendEndo f g = f ∘ g

@0 split2Spec : ∀ {a : Set} (x : Int) (k : Int -> Int -> a) -> split2 x k ≡ k x x
split2Spec x k = eqSubst (\ p -> withPair p k ≡ k x x) (eqSym (dupIntSpec x)) refl

@0 split3Spec : ∀ {a : Set} (x : Int) (k : Int -> Int -> Int -> a) -> split3 x k ≡ k x x x
split3Spec x k =
  eqTrans
    (split2Spec x (\ x0 x12 -> split2 x12 (\ x1 x2 -> k x0 x1 x2)))
    (split2Spec x (\ x1 x2 -> k x x1 x2))

@0 endoLeftId : ∀ {a : Set} (f : a -> a) (x : a) -> mappendEndo memptyEndo f x ≡ f x
endoLeftId _ _ = refl

@0 endoRightId : ∀ {a : Set} (f : a -> a) (x : a) -> mappendEndo f memptyEndo x ≡ f x
endoRightId _ _ = refl

@0 endoAssoc : ∀ {a : Set} (f g h : a -> a) (x : a) ->
               mappendEndo (mappendEndo f g) h x ≡ mappendEndo f (mappendEndo g h) x
endoAssoc _ _ _ _ = refl

{-# COMPILE AGDA2HS withPair #-}
{-# COMPILE AGDA2HS split2 #-}
{-# COMPILE AGDA2HS split3 #-}
{-# COMPILE AGDA2HS split4 #-}
{-# COMPILE AGDA2HS split5 #-}
{-# COMPILE AGDA2HS split6 #-}
{-# COMPILE AGDA2HS split7 #-}
{-# COMPILE AGDA2HS split8 #-}
{-# COMPILE AGDA2HS splitBool2 #-}
{-# COMPILE AGDA2HS splitBool4 #-}
{-# COMPILE AGDA2HS splitBool8 #-}
{-# COMPILE AGDA2HS memptyEndo #-}
{-# COMPILE AGDA2HS mappendEndo #-}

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



absAff : Int -> Int -> Int
absAff x0 x1 = (if x0 < 0 then (0 - 1) else 1) * x1

monusAff : Int -> Int -> Int -> Int -> Int
monusAff a0 a1 b0 b1 = if b0 < a0 then a1 - b1 else 0

reluAff : Int -> Int -> Int
reluAff x0 x1 = monusAff x0 x1 0 0

qmulAff : Int -> Int -> Int -> Int
qmulAff sh a b = hsShiftR (a * b) sh

bdivAff : Int -> Int -> Int -> Int
bdivAff num inv30 sh = hsShiftR (num * inv30) sh

whbfPairAff : Int -> Int -> Int -> Int -> (Int × Int)
whbfPairAff x0a x1a x0b x1b = (hsShiftR (x0a + x1a) 1 , hsShiftR (x0b - x1b) 1)

------------------------------------------------------------------------
-- INTEGER-ONLY NEURAL KERNELS
--
-- Q26 activations and optimizer arithmetic. Quantmoid4 is the
-- piecewise-quadratic integer sigmoid used by NNUE kernels. Reciprocal
-- uses bounded normalization followed by eight Newton steps.
------------------------------------------------------------------------

q26One : Int
q26One = 67108864

q26Two : Int
q26Two = 134217728

q26Half : Int
q26Half = 33554432

absIntAff : Int -> Int
absIntAff x =
  split2 x (\ x0 x1 -> if x0 < 0 then 0 - x1 else x1)

maxIntAff : Int -> Int -> Int
maxIntAff a b =
  split2 a (\ a0 a1 ->
    split2 b (\ b0 b1 -> if a0 < b0 then b1 else a1))

boolOrAff : Bool -> Bool -> Bool
boolOrAff False b = b
boolOrAff True  _ = True

normalizeDenominatorQ26 : Nat -> Int -> Int -> (Int × Int)
normalizeDenominatorQ26 zero d exponent = (d , exponent)
normalizeDenominatorQ26 (suc n) d exponent =
  split3 d (\ d0 d1 d2 ->
    if q26One < d0
    then normalizeDenominatorQ26 n (hsShiftR d2 1) (exponent + 1)
    else if d1 < q26Half
         then normalizeDenominatorQ26 n (hsShiftL d2 1) (exponent - 1)
         else (d2 , exponent))

reciprocalNewtonStepQ26 : Int -> Int -> Int
reciprocalNewtonStepQ26 denominator reciprocal =
  split2 reciprocal (\ r0 r1 ->
    qmulAff 26 r0 (q26Two - qmulAff 26 denominator r1))

reciprocalQ26 : Int -> Int
reciprocalQ26 denominator =
  split2 denominator (\ d0 d1 ->
    withPair
      (normalizeDenominatorQ26 16 (if d0 < 1 then q26Half else d1) 0)
      (\ mantissa exponent ->
        split8 mantissa (\ m0 m1 m2 m3 m4 m5 m6 m7 ->
          let r0 = q26One
              r1 = reciprocalNewtonStepQ26 m0 r0
              r2 = reciprocalNewtonStepQ26 m1 r1
              r3 = reciprocalNewtonStepQ26 m2 r2
              r4 = reciprocalNewtonStepQ26 m3 r3
              r5 = reciprocalNewtonStepQ26 m4 r4
              r6 = reciprocalNewtonStepQ26 m5 r5
              r7 = reciprocalNewtonStepQ26 m6 r6
              r8 = reciprocalNewtonStepQ26 m7 r7
          in split2 exponent (\ e0 e1 ->
               if e0 < 0
               then hsShiftL r8 (0 - e0)
               else hsShiftR r8 e1)))

quantmoid4Q26 : Int -> Int
quantmoid4Q26 x =
  split2 x (\ xMagnitude xSign ->
    let magnitude = absIntAff xMagnitude
        scaledRaw = hsShiftR (magnitude * 127) 26
        scaled = if 127 < scaledRaw then 127 else scaledRaw
        v = scaled - 127
    in split2 v (\ v0 v1 ->
         let square = hsShiftR (v0 * v1) 8
         in split2 square (\ square0 square1 ->
              let output =
                    if 0 < xSign then 126 - square0 else square1
              in hsShiftR (output * 35461414388744) 26)))

-- spread = sin^2(theta); 1 - 2*spread is the rational double-angle
-- cosine coordinate. It replaces an externally supplied cosine value.
spreadCosQ26 : Int -> Int
spreadCosQ26 spread = q26One - hsShiftL spread 1


-- [2/2] Padé exp after x/4 range reduction; two squarings recover exp(x).
-- The input is clamped to [-4,4], keeping the denominator positive and the
-- fixed-point intermediates bounded. This is an approximation, not exp.
clampQ26 : Int -> Int
clampQ26 x =
  split2 x (\ x0 x1 ->
    if x0 < (0 - 268435456) then 0 - 268435456
    else if 268435456 < x1 then 268435456
    else x1)

padeExpQ26 : Int -> Int
padeExpQ26 x =
  split2 (clampQ26 x) (\ clamped _ ->
    let reduced = hsShiftR clamped 2
        square = qmulAff 26 reduced reduced
        linear = qmulAff 26 402653184 reduced
    in split2 square (\ squareNumerator squareDenominator ->
         split2 linear (\ linearNumerator linearDenominator ->
           let numerator = 805306368 + linearNumerator + squareNumerator
               denominator = (805306368 - linearDenominator) + squareDenominator
               base = qmulAff 26 numerator (reciprocalQ26 denominator)
               square1 = qmulAff 26 base base
           in qmulAff 26 square1 square1)))

-- NoisyNet parameter-space transform: theta = mu + sigma * epsilon.
-- epsilon is supplied by the caller's centered Gaussian source.
noisyParameterQ26 : Int -> Int -> Int -> Int
noisyParameterQ26 mean sigma gaussian =
  mean + qmulAff 26 sigma gaussian

-- Learned log-normal time factor exp(mu + sigma*z), using the Padé/Newton
-- approximation above. mu and sigma remain ordinary learned Q26 parameters.
lognormalTimeQ26 : Int -> Int -> Int -> Int
lognormalTimeQ26 mu sigma gaussian =
  padeExpQ26 (noisyParameterQ26 mu sigma gaussian)

-- Pairwise integer MAD normalization with the configured epsilon floor.
integerMadNormPairQ26 : Int -> Int -> Int -> (Int × Int)
integerMadNormPairQ26 epsilon x y =
  split2 x (\ xMean xDeviation ->
    split2 y (\ yMean yDeviation ->
      let mean = hsShiftR (xMean + yMean) 1
      in split2 mean (\ mean0 mean1 ->
           let dx = xDeviation - mean0
               dy = yDeviation - mean1
           in split2 dx (\ dxMagnitude dxValue ->
                split2 dy (\ dyMagnitude dyValue ->
                  let mad =
                        hsShiftR
                          (absIntAff dxMagnitude + absIntAff dyMagnitude) 1
                      denominator = maxIntAff epsilon mad
                      inverse = reciprocalQ26 denominator
                  in split2 inverse (\ inv0 inv1 ->
                       (qmulAff 26 dxValue inv0 ,
                        qmulAff 26 dyValue inv1))))))

-- Quantile absolute/pinball gradient. The zero-residual subgradient is zero.
quantileMaeGradientQ26 : Int -> Int -> Int -> Int -> Int
quantileMaeGradientQ26 tau oneMinusTau prediction target =
  split2 prediction (\ p0 p1 ->
    split2 target (\ t0 t1 ->
      if p0 < t0 then 0 - tau
      else if t1 < p1 then oneMinusTau
      else 0))

duelingExpectedAdvantage4 :
  Int -> Int -> Int -> Int -> Int ->
  Bool -> Bool -> Bool -> Bool -> Int
duelingExpectedAdvantage4 temperature q0 q1 q2 q3 b0 b1 b2 b3 =
  split4 q0 (\ q0m q0s q0p q0mean ->
  split4 q1 (\ q1m q1s q1p q1mean ->
  split4 q2 (\ q2m q2s q2p q2mean ->
  split4 q3 (\ q3m q3s q3p q3mean ->
  splitBool2 b0 (\ b0m b0w ->
  splitBool2 b1 (\ b1m b1w ->
  splitBool2 b2 (\ b2m b2w ->
  splitBool2 b3 (\ b3m b3w ->
    let anyLegal = boolOrAff b0m (boolOrAff b1m (boolOrAff b2m b3m))
        q0Masked = if b0m then q0m else 0 - q26One
        q1Masked = if b1m then q1m else 0 - q26One
        q2Masked = if b2m then q2m else 0 - q26One
        q3Masked = if b3m then q3m else 0 - q26One
        qMax = maxIntAff q0Masked
                 (maxIntAff q1Masked (maxIntAff q2Masked q3Masked))
    in split4 qMax (\ top0 top1 top2 top3 ->
       splitBool4 anyLegal (\ any0 _ _ _ ->
         if any0 then
           split4 temperature (\ t0 t1 t2 t3 ->
             let w0 = if b0w then quantmoid4Q26 (hsShiftR (q0s - top0) t0) else 0
                 w1 = if b1w then quantmoid4Q26 (hsShiftR (q1s - top1) t1) else 0
                 w2 = if b2w then quantmoid4Q26 (hsShiftR (q2s - top2) t2) else 0
                 w3 = if b3w then quantmoid4Q26 (hsShiftR (q3s - top3) t3) else 0
             in split2 w0 (\ w0sum w0product ->
                split2 w1 (\ w1sum w1product ->
                split2 w2 (\ w2sum w2product ->
                split2 w3 (\ w3sum w3product ->
                  let denominator = ((w0sum + w1sum) + w2sum) + w3sum
                      weighted =
                        ((qmulAff 26 w0product q0p +
                          qmulAff 26 w1product q1p) +
                          qmulAff 26 w2product q2p) +
                          qmulAff 26 w3product q3p
                      meanAdvantage =
                        hsShiftR (((q0mean + q1mean) + q2mean) + q3mean) 2
                      inverse = reciprocalQ26 denominator
                      expectedAdvantage = qmulAff 26 weighted inverse
                  in expectedAdvantage - meanAdvantage))))
         else 0))))))))

recurrentInputQ26 : Int -> Int -> Int -> Int -> Int -> Int
recurrentInputQ26 shift inputWeight recurrentWeight input previousHidden =
  qmulAff shift inputWeight input +
  qmulAff shift recurrentWeight previousHidden


qm4Aff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4Aff _ _ _ _ _ x0 _ _ _ _ _ _ = quantmoid4Q26 x0

qm4GeLUAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4GeLUAff q1a q1b q1c q1d q1e sh x0 x1 x2 x3 x4 x5 x6 =
  qmulAff sh x0 (qm4Aff q1a q1b q1c q1d q1e x1 x2 x3 x4 x5 x6 0)

magStreamStepAff :
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Bool ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  @0 (optCtx ⊢ :- (○ (↓ (↑ 𝟙)))) ->
  (Int × Int)
magStreamStepAff shift _ _ _ epsilon betaQ _ l2KeepQ False w v grad0 x0 grad1 x1 lr _ _ _ =
  let gradient = qmulAff shift grad0 x0 + qmulAff shift grad1 x1
  in split2 gradient (\ gradientMagnitude gradientUpdate ->
       let magnitude = absIntAff gradientMagnitude
           decayedMoment = qmulAff shift betaQ v
           nextMoment = maxIntAff decayedMoment magnitude
       in split2 nextMoment (\ momentForDenominator momentForState ->
            let inverse = reciprocalQ26 (momentForDenominator + epsilon)
                normalizedGradient = qmulAff shift gradientUpdate inverse
                update = qmulAff shift lr normalizedGradient
                decayedWeight = qmulAff shift w l2KeepQ
            in (decayedWeight + update , momentForState)))
magStreamStepAff shift _ _ _ epsilon betaQ l2DecayQ _ True w v grad0 x0 grad1 x1 lr _ _ _ =
  split2 w (\ weightForDecay weightForUpdate ->
    let rawGradient = qmulAff shift grad0 x0 + qmulAff shift grad1 x1
        gradient = rawGradient - qmulAff shift l2DecayQ weightForDecay
    in split2 gradient (\ gradientMagnitude gradientUpdate ->
         let magnitude = absIntAff gradientMagnitude
             decayedMoment = qmulAff shift betaQ v
             nextMoment = maxIntAff decayedMoment magnitude
         in split2 nextMoment (\ momentForDenominator momentForState ->
              let inverse = reciprocalQ26 (momentForDenominator + epsilon)
                  normalizedGradient = qmulAff shift gradientUpdate inverse
                  update = qmulAff shift lr normalizedGradient
              in (weightForUpdate + update , momentForState)))
{-# COMPILE AGDA2HS absAff #-}
{-# COMPILE AGDA2HS monusAff #-}
{-# COMPILE AGDA2HS reluAff #-}
{-# COMPILE AGDA2HS qmulAff #-}
{-# COMPILE AGDA2HS bdivAff #-}
{-# COMPILE AGDA2HS whbfPairAff #-}
{-# COMPILE AGDA2HS qm4Aff #-}
{-# COMPILE AGDA2HS qm4GeLUAff #-}
{-# COMPILE AGDA2HS magStreamStepAff #-}
{-# COMPILE AGDA2HS absIntAff #-}
{-# COMPILE AGDA2HS maxIntAff #-}
{-# COMPILE AGDA2HS normalizeDenominatorQ26 #-}
{-# COMPILE AGDA2HS reciprocalNewtonStepQ26 #-}
{-# COMPILE AGDA2HS reciprocalQ26 #-}
{-# COMPILE AGDA2HS quantmoid4Q26 #-}
{-# COMPILE AGDA2HS spreadCosQ26 #-}
{-# COMPILE AGDA2HS clampQ26 #-}
{-# COMPILE AGDA2HS padeExpQ26 #-}
{-# COMPILE AGDA2HS noisyParameterQ26 #-}
{-# COMPILE AGDA2HS lognormalTimeQ26 #-}
{-# COMPILE AGDA2HS integerMadNormPairQ26 #-}
{-# COMPILE AGDA2HS quantileMaeGradientQ26 #-}
{-# COMPILE AGDA2HS duelingExpectedAdvantage4 #-}
{-# COMPILE AGDA2HS recurrentInputQ26 #-}

data Model : Set where
  MkModel :
    Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
    Int -> Int -> Int -> Int -> Int -> Int ->
    Model

data Fuel : Set where
  FZero : Fuel
  FSuc  : Fuel -> Fuel

{-# COMPILE AGDA2HS Model #-}
{-# COMPILE AGDA2HS Fuel #-}

dupFuel : Fuel -> AffPair Fuel Fuel
dupFuel FZero    = MkAffPair FZero FZero
dupFuel (FSuc n) = withAffPair (dupFuel n) (\ a b -> MkAffPair (FSuc a) (FSuc b))

addFuel : Fuel -> Fuel -> Fuel
addFuel FZero    m = m
addFuel (FSuc n) m = FSuc (addFuel n m)

mulFuel : Fuel -> Fuel -> Fuel
mulFuel FZero    _ = FZero
mulFuel (FSuc n) m = withAffPair (dupFuel m) (\ m0 m1 -> addFuel m0 (mulFuel n m1))

powFuel : Int -> Fuel -> Int
powFuel _ FZero    = 1
powFuel b (FSuc e) = split2 b (\ b0 b1 -> b0 * powFuel b1 e)

@0 modelToEl : ∀ {e} -> Model -> El (dN 18) e modelElTy
modelToEl (MkModel a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17) =
  MkAffPair a0 (MkAffPair a1 (MkAffPair a2 (MkAffPair a3 (MkAffPair a4 (MkAffPair a5
  (MkAffPair a6 (MkAffPair a7 (MkAffPair a8 (MkAffPair a9 (MkAffPair a10 (MkAffPair a11
  (MkAffPair a12 (MkAffPair a13 (MkAffPair a14 (MkAffPair a15 (MkAffPair a16 a17))))))))))))))))

@0 elToModel : ∀ {e} -> El (dN 18) e modelElTy -> Model
elToModel (MkAffPair a0 (MkAffPair a1 (MkAffPair a2 (MkAffPair a3 (MkAffPair a4 (MkAffPair a5
  (MkAffPair a6 (MkAffPair a7 (MkAffPair a8 (MkAffPair a9 (MkAffPair a10 (MkAffPair a11
  (MkAffPair a12 (MkAffPair a13 (MkAffPair a14 (MkAffPair a15 (MkAffPair a16 a17))))))))))))))))) =
  MkModel a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17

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
qm4GeLUSame _ sh v7 = qmulAff sh v7 (quantmoid4Q26 v7)

magStep4 : Int -> Int -> Int -> Int -> Int -> Bool -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> (Int × Int)
magStep4 s5 epsilon b l2d l2k lc w v g0 x0 g1 x1 lr iv =
  split4 s5 (\ sa sb sc sd ->
    magStreamStepAff sa sb sc sd epsilon b l2d l2k lc w v g0 x0 g1 x1 lr iv 28 optCert)

stepModelRaw :
  Hyper -> Model -> Bool ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model
stepModelRaw
  (MkHyper q1 sh _ _ _ lrSh betaQ l2KeepQ epsQ _ _ gammaQ munchSh tempSh noisySh)
  (MkModel k0 kv0 k1 kv1 wi wiv wig wigv wfg wfgv wog wogv vw vwv aw awv c hPrev)
  l2Coupled
  x0 x1 eIn eOut r3 lpi advM piB vNext aNext mNext tau omTau spreadT _invMad invVel =
  splitBool8 l2Coupled (\ lc0 lc1 lc2 lc3 lc4 lc5 lc6 lc7 ->
  split2 epsQ (\ epsNorm epsOpt ->
  split8 epsOpt (\ eps0 eps1 eps2 eps3 eps4 eps5 eps6 eps7 ->
  split7 sh (\ sA sB sC sD sE sF sMag ->
  split8 sMag (\ sm0 sm1 sm2 sm3 sm4 sm5 sm6 sm7 ->
  split8 q1 (\ q1a q1b q1c q1d q1e q1f q1g q1h ->
  split8 betaQ (\ b0 b1 b2 b3 b4 b5 b6 b7 ->
  split2 l2KeepQ (\ l2kA l2kB ->
  split8 l2kA (\ l0 l1 l2 l3 l4 l5 l6 l7 ->
  split8 (q1h - l2kB) (\ d0 d1 d2 d3 d4 d5 d6 d7 ->
  split8 invVel (\ iv0 iv1 iv2 iv3 iv4 iv5 iv6 iv7 ->
  split3 (hsShiftR q1a lrSh) (\ lrA lrB lr2raw ->
  split6 (hsShiftR lr2raw 1) (\ lr2a lr2b lr2c lr2d lr2e lr2f ->
  split2 x0 (\ x0a x0b ->
  split2 x1 (\ x1a x1b ->
  withPair (whbfPairAff x0a x1a x0b x1b) (\ wx0 wx1 ->
  split3 wx0 (\ wx0a wx0b wx0c ->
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
  split2 hPrev (\ hRec0 hRec1 ->
  split6 (recurrentInputQ26 sA1 k1a k0a wx0a hRec0) (\ f0a f0b f0c f0d f0e f0f ->
  split3 (recurrentInputQ26 sA3 k1b k0b wx1 hRec1) (\ f1a f1b f1c ->
  split2 (qmulAff sB0 wia f0a) (\ p0a p0b ->
  withPair (integerMadNormPairQ26 epsNorm p0a (p0b + qmulAff sB1 wib f1a)) (\ _ normalizedFeature ->
  split3 normalizedFeature (\ rna rnb rnc ->
  split4 sC (\ sC0 sC1 sC2 sC3 ->
  split4 sD (\ sD0 sD1 sD2 sD3 ->
  split2 (qm4Same q1b (qmulAff sB2 wiga f0b)) (\ iga igb ->
  split2 (qm4Same q1d (qmulAff sC0 woga f0d)) (\ oga ogb ->
  split3 (qmulAff sC1 (qm4Same q1c (qmulAff sB3 wfga f0c)) ca + qmulAff sC2 iga rna) (\ cLin0 cLin1 cLin2 ->
  split4 (reluAff cLin0 cLin1) (\ cNxt0 cNxt1 cNxt2 cNxt3 ->
  split3 (qmulAff sC3 oga cNxt0) (\ hNxtA hNxtB hNxtC ->
  split2 (qm4GeLUSame q1e sD0 hNxtA) (\ hOut0 hOut1 ->
  split6 (qmulAff sD3 hOut0 (q1f + spreadCosQ26 spreadT)) (\ hIqn0 hIqn1 hIqn2 hIqn3 hIqn4 hIqn5 ->
  split8 sE (\ sE0 sE1 sE2 sE3 sE4 sE5 sE6 sE7 ->
  split5
    (quantileMaeGradientQ26 tau omTau
      (qmulAff sE2 vwa hIqn0 + (qmulAff sE3 awa hIqn1 - advM) + hsShiftR (qmulAff sE0 hOut1 (qmulAff sE1 eIn eOut)) noisySh)
      (r3 + hsShiftR lpi munchSh + qmulAff sE4 gammaQ (vNext + qmulAff sE5 piB (aNext - mNext))))
    (\ dk0 dk1 dk2 dk3 dk4 ->
  split3 (qmulAff sE7 (qmulAff sE6 dk0 (vwb + awb)) q1g) (\ dH0 dH1 dH2 ->
  split2 sF (\ sF0 sF1 ->
  split5 (if 0 < cLin2 then qmulAff sF0 dH0 ogb else 0) (\ dC0 dC1 dC2 dC3 dC4 ->
  split6 (qmulAff sF1 dC0 igb) (\ dRn0 dRn1 dRn2 dRn3 dRn4 dRn5 ->
  withPair (magStep4 sm0 eps0 b0 d0 l0 lc0 vwc  vwv  dk1  hIqn2 dk2  hIqn3 lrA  iv0) (\ vwn  vwvn  ->
  withPair (magStep4 sm1 eps1 b1 d1 l1 lc1 awc  awv  dk3  hIqn4 dk4  hIqn5 lrB  iv1) (\ awn  awvn  ->
  withPair (magStep4 sm2 eps2 b2 d2 l2 lc2 wic  wiv  dRn0 f0e   dRn1 f0f   lr2a iv2) (\ win  wivn  ->
  withPair (magStep4 sm3 eps3 b3 d3 l3 lc3 k0c  kv0  dRn2 wx0b  dRn3 wx0c  lr2b iv3) (\ k0n  kv0n  ->
  withPair (magStep4 sm4 eps4 b4 d4 l4 lc4 k1c  kv1  dRn4 f1b   dRn5 f1c   lr2c iv4) (\ k1n  kv1n  ->
  withPair (magStep4 sm5 eps5 b5 d5 l5 lc5 wigb wigv dC1  rnb   dC2  rnc   lr2d iv5) (\ wign wigvn ->
  withPair (magStep4 sm6 eps6 b6 d6 l6 lc6 wfgb wfgv dC3  cb    dC4  cc    lr2e iv6) (\ wfgn wfgvn ->
  withPair (magStep4 sm7 eps7 b7 d7 l7 lc7 wogb wogv dH1  cNxt1 dH2  cNxt2 lr2f iv7) (\ wogn wogvn ->
    hsSeq hNxtB
      (MkModel
        k0n  kv0n  k1n  kv1n
        win  wivn  wign wigvn
        wfgn wfgvn wogn wogvn
        vwn  vwvn  awn  awvn
        cNxt3 hNxtC)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

boundedMarkovGoAff : Int -> List Bool -> Int
boundedMarkovGoAff _   []       = 0 - 1
boundedMarkovGoAff idx (b ∷ bs) =
  split2 idx (\ i0 i1 ->
    if b then i0 else boundedMarkovGoAff (i1 + 1) bs)

boundedMarkovListAff : List Bool -> Int
boundedMarkovListAff bs = boundedMarkovGoAff 0 bs

bellmanPairStep : Int -> AffPair Int (AffPair Int Int) -> AffPair Int (AffPair Int Int)
bellmanPairStep sc acc =
  withAffPair acc (\ idx best ->
    withAffPair best (\ bestIdx bestScore ->
      split3 idx (\ i0 i1 _ ->
        split2 sc (\ s0 s1 ->
          split2 bestScore (\ b0 b1 ->
            MkAffPair (i0 + 1) (if b0 < s0 then MkAffPair i1 s1 else MkAffPair bestIdx b1))))))

bellmanGoAff : List Int -> AffPair Int (AffPair Int Int) -> Int
bellmanGoAff []       acc = withAffPair acc (\ _ best -> withAffPair best (\ bestIdx _ -> bestIdx))
bellmanGoAff (x ∷ xs) acc = bellmanGoAff xs (bellmanPairStep x acc)

bellmanSelectListAff : List Int -> Int
bellmanSelectListAff []       = 0
bellmanSelectListAff (x ∷ xs) = bellmanGoAff xs (MkAffPair 1 (MkAffPair 0 x))

rolloutListAff : List (Model -> Model) -> Model -> Model
rolloutListAff []       m = memptyEndo m
rolloutListAff (f ∷ fs) m = mappendEndo (rolloutListAff fs) f m

rollout3Aff : (Model -> Model) -> (Model -> Model) -> (Model -> Model) -> Model -> Model
rollout3Aff f0 f1 f2 m = rolloutListAff (f0 ∷ f1 ∷ f2 ∷ []) m

stepModelWithPolicyCore :
  Hyper -> Bool ->
  Int -> Int -> Int -> Int ->
  Bool -> Bool -> Bool -> Bool ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model -> Model
stepModelWithPolicyCore h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM _piB vNext _aNext _mNext tau omTau spreadT _invMad invVel m =
  let expectedAdvantage =
        duelingExpectedAdvantage4 (tempShift h) q0 q1 q2 q3 b0 b1 b2 b3
  in mappendEndo memptyEndo
       (\ cur -> stepModelRaw h cur l2Coupled x0 x1 eIn eOut r3 lpi advM (qOne h) vNext expectedAdvantage 0 tau omTau spreadT 0 invVel)
       m

{-# COMPILE AGDA2HS dupFuel #-}
{-# COMPILE AGDA2HS addFuel #-}
{-# COMPILE AGDA2HS mulFuel #-}
{-# COMPILE AGDA2HS powFuel #-}
{-# COMPILE AGDA2HS initModel #-}
{-# COMPILE AGDA2HS qm4Same #-}
{-# COMPILE AGDA2HS qm4GeLUSame #-}
{-# COMPILE AGDA2HS magStep4 #-}
{-# COMPILE AGDA2HS stepModelRaw #-}
{-# COMPILE AGDA2HS boundedMarkovGoAff #-}
{-# COMPILE AGDA2HS boundedMarkovListAff #-}
{-# COMPILE AGDA2HS bellmanPairStep #-}
{-# COMPILE AGDA2HS bellmanGoAff #-}
{-# COMPILE AGDA2HS bellmanSelectListAff #-}
{-# COMPILE AGDA2HS rolloutListAff #-}
{-# COMPILE AGDA2HS rollout3Aff #-}
{-# COMPILE AGDA2HS stepModelWithPolicyCore #-}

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
  isRuntimeArg (arg-info _ (modality _ quantity-0)) = False
  isRuntimeArg (arg-info _ (modality _ quantity-ω)) = True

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

  mutual
    auditTermVec : Term -> (List Nat × Bool)
    auditTermVec (var x es) =
      let (ec , ok) = auditElimsVec es
      in (incAt x ec , ok)
    auditTermVec (con _ es) = auditElimsVec es
    auditTermVec (def f es) =
      let (ec , ok) = auditElimsVec es
      in (ec , ok && not (isForbiddenRawDup f))
    auditTermVec (lam _ (reflAbs _ body)) = popLam0 (auditTermVec body)
    auditTermVec (pat-lam cs es) =
      let (ec , eok) = auditElimsVec es
          (cc , cok) = auditClausesVec cs
      in (vecAdd ec cc , eok && cok)
    auditTermVec (lit _)       = ([] , True)
    auditTermVec (meta _ es)   = auditElimsVec es
    auditTermVec unknown       = ([] , True)
    auditTermVec (reflPi _ _)  = ([] , True)
    auditTermVec (agda-sort _) = ([] , True)

    auditElimsVec : List (Arg Term) -> (List Nat × Bool)
    auditElimsVec [] = ([] , True)
    auditElimsVec (arg info t ∷ es) =
      if isRuntimeArg info
        then (let (c1 , ok1) = auditTermVec t
                  (c2 , ok2) = auditElimsVec es
              in (vecAdd c1 c2 , ok1 && ok2))
        else auditElimsVec es

    auditClausesVec : List Clause -> (List Nat × Bool)
    auditClausesVec [] = ([] , True)
    auditClausesVec (absurd-clause _ _ ∷ cs) = auditClausesVec cs
    auditClausesVec (clause tel _ body ∷ cs) =
      let (bcs , bok)           = auditTermVec body
          (_ , (inOk , outerCs)) = peelTel (reverseList tel) bcs
          (ccs , cok)           = auditClausesVec cs
      in (vecMax outerCs ccs , bok && inOk && cok)

  auditOneClause : Clause -> (List Occur × Bool)
  auditOneClause (absurd-clause _ _) = ([] , True)
  auditOneClause (clause tel _ body) =
    let (bcs , bok)         = auditTermVec body
        (occs , (inOk , _)) = peelTel (reverseList tel) bcs
    in (reverseList occs , bok && inOk)

  auditTopClauses : List Clause -> (List Occur × Bool)
  auditTopClauses []       = ([] , True)
  auditTopClauses (c ∷ []) = auditOneClause c
  auditTopClauses (c ∷ c2 ∷ cs) =
    let (o1 , ok1) = auditOneClause c
        (o2 , ok2) = auditTopClauses (c2 ∷ cs)
    in (appOccs o1 o2 , ok1 && ok2)

  checkSingleFn : Name -> TC (List Occur)
  checkSingleFn fn =
    getDefinition fn >>=TC \ d -> caseDef d
    where
      caseDef : Definition -> TC (List Occur)
      caseDef (function cs) with auditTopClauses cs
      ... | (_    , False) =
        typeError
          ( strErr "Affine violation in "
          ∷ strErr (primShowQName fn)
          ∷ strErr ": @ω binder used >1 time or forbidden dupInt!"
          ∷ [] )
      ... | (occs , True)  = returnTC occs
      caseDef (data-type _ _)   = typeError (strErr "Expected function definition for affine check" ∷ [])
      caseDef (record-type _ _) = typeError (strErr "Expected function definition for affine check" ∷ [])
      caseDef (data-cons _ _)   = typeError (strErr "Expected function definition for affine check" ∷ [])
      caseDef axiom             = typeError (strErr "Expected function definition for affine check" ∷ [])
      caseDef prim-fun          = typeError (strErr "Expected function definition for affine check" ∷ [])

  checkManyFns : List Name -> TC (List Occur)
  checkManyFns []       = returnTC []
  checkManyFns (f ∷ fs) =
    checkSingleFn f >>=TC \ o1 ->
      checkManyFns fs >>=TC \ o2 ->
        returnTC (appOccs o1 o2)

  @0 natToInt : Nat -> Int
  natToInt zero    = 0
  natToInt (suc n) = natToInt n + 1

  @0 idxAt : Nat -> Int
  idxAt zero          = 0
  idxAt (suc zero)    = 1
  idxAt (suc (suc n)) = idxAt (suc n) + 1

  @0 maybeNatToInt : MaybeNat -> Int
  maybeNatToInt noneNat     = 0 - 1
  maybeNatToInt (someNat n) = natToInt n

  @0 nthBool4 : Bool -> Bool -> Bool -> Bool -> Nat -> Bool
  nthBool4 b0 _  _  _  zero                      = b0
  nthBool4 _  b1 _  _  (suc zero)                = b1
  nthBool4 _  _  b2 _  (suc (suc zero))          = b2
  nthBool4 _  _  _  b3 (suc (suc (suc zero)))    = b3
  nthBool4 _  _  _  _  (suc (suc (suc (suc _)))) = False

  @0 nthInt4 : Int -> Int -> Int -> Int -> Nat -> Int
  nthInt4 q0 _  _  _  zero                = q0
  nthInt4 _  q1 _  _  (suc zero)          = q1
  nthInt4 _  _  q2 _  (suc (suc zero))    = q2
  nthInt4 _  _  _  q3 (suc (suc (suc _))) = q3

  @0 boundedMarkovGoStep :
    ∀ (k : Nat) (b : Bool) (bs : List Bool) ->
    boundedMarkovGoAff (natToInt k) (b ∷ bs)
    ≡ (if b then natToInt k else boundedMarkovGoAff (natToInt (suc k)) bs)
  boundedMarkovGoStep k b bs =
    split2Spec (natToInt k) (\ i0 i1 -> if b then i0 else boundedMarkovGoAff (i1 + 1) bs)

  @0 boundedMarkov4Bridge :
    ∀ (b0 b1 b2 b3 : Bool) ->
    boundedMarkovListAff (b0 ∷ b1 ∷ b2 ∷ b3 ∷ [])
    ≡ maybeNatToInt (boundedAffineMarkov 3 (nthBool4 b0 b1 b2 b3))
  boundedMarkov4Bridge True b1 b2 b3 =
    boundedMarkovGoStep 0 True (b1 ∷ b2 ∷ b3 ∷ [])
  boundedMarkov4Bridge False True b2 b3 =
    eqTrans
      (boundedMarkovGoStep 0 False (True ∷ b2 ∷ b3 ∷ []))
      (boundedMarkovGoStep 1 True (b2 ∷ b3 ∷ []))
  boundedMarkov4Bridge False False True b3 =
    eqTrans
      (boundedMarkovGoStep 0 False (False ∷ True ∷ b3 ∷ []))
      (eqTrans
        (boundedMarkovGoStep 1 False (True ∷ b3 ∷ []))
        (boundedMarkovGoStep 2 True (b3 ∷ [])))
  boundedMarkov4Bridge False False False True =
    eqTrans
      (boundedMarkovGoStep 0 False (False ∷ False ∷ True ∷ []))
      (eqTrans
        (boundedMarkovGoStep 1 False (False ∷ True ∷ []))
        (eqTrans
          (boundedMarkovGoStep 2 False (True ∷ []))
          (boundedMarkovGoStep 3 True [])))
  boundedMarkov4Bridge False False False False =
    eqTrans
      (boundedMarkovGoStep 0 False (False ∷ False ∷ False ∷ []))
      (eqTrans
        (boundedMarkovGoStep 1 False (False ∷ False ∷ []))
        (eqTrans
          (boundedMarkovGoStep 2 False (False ∷ []))
          (boundedMarkovGoStep 3 False [])))

  @0 bellmanPairStepSpec :
    ∀ (sc idx bestIdx bestScore : Int) ->
    bellmanPairStep sc (MkAffPair idx (MkAffPair bestIdx bestScore))
    ≡ MkAffPair (idx + 1) (if bestScore < sc then MkAffPair idx sc else MkAffPair bestIdx bestScore)
  bellmanPairStepSpec sc idx bestIdx bestScore =
    eqTrans
      (split3Spec idx (\ i0 i1 _ ->
        split2 sc (\ s0 s1 ->
          split2 bestScore (\ b0 b1 ->
            MkAffPair (i0 + 1) (if b0 < s0 then MkAffPair i1 s1 else MkAffPair bestIdx b1)))))
      (eqTrans
        (split2Spec sc (\ s0 s1 ->
          split2 bestScore (\ b0 b1 ->
            MkAffPair (idx + 1) (if b0 < s0 then MkAffPair idx s1 else MkAffPair bestIdx b1))))
        (split2Spec bestScore (\ b0 b1 ->
          MkAffPair (idx + 1) (if b0 < sc then MkAffPair idx sc else MkAffPair bestIdx b1))))

  @0 pairIfEq :
    ∀ (b : Bool) (idx k : Nat) (f : Nat -> Int) ->
    (if b then MkAffPair (idxAt idx) (f idx) else MkAffPair (idxAt k) (f k))
    ≡ MkAffPair (idxAt (if b then idx else k)) (f (if b then idx else k))
  pairIfEq False _ _ _ = refl
  pairIfEq True  _ _ _ = refl

  @0 bellman4Bridge :
    ∀ (q0 q1 q2 q3 : Int) ->
    bellmanSelectListAff (q0 ∷ q1 ∷ q2 ∷ q3 ∷ [])
    ≡ idxAt (bellmanSelectAff 3 (nthInt4 q0 q1 q2 q3))
  bellman4Bridge q0 q1 q2 q3 =
    let f  = nthInt4 q0 q1 q2 q3
        s1 = bellmanSelectAff 1 f
        s2 = bellmanSelectAff 2 f
        st1 : bellmanPairStep q1 (MkAffPair (idxAt 1) (MkAffPair (idxAt 0) (f 0)))
              ≡ MkAffPair (idxAt 2) (MkAffPair (idxAt s1) (f s1))
        st1 = eqTrans (bellmanPairStepSpec q1 (idxAt 1) (idxAt 0) (f 0))
                (eqCong (MkAffPair (idxAt 2)) (pairIfEq (f 0 < f 1) 1 0 f))
        st2 : bellmanPairStep q2 (MkAffPair (idxAt 2) (MkAffPair (idxAt s1) (f s1)))
              ≡ MkAffPair (idxAt 3) (MkAffPair (idxAt s2) (f s2))
        st2 = eqTrans (bellmanPairStepSpec q2 (idxAt 2) (idxAt s1) (f s1))
                (eqCong (MkAffPair (idxAt 3)) (pairIfEq (f s1 < f 2) 2 s1 f))
        st3 : bellmanPairStep q3 (MkAffPair (idxAt 3) (MkAffPair (idxAt s2) (f s2)))
              ≡ MkAffPair (idxAt 4) (MkAffPair (idxAt (bellmanSelectAff 3 f)) (f (bellmanSelectAff 3 f)))
        st3 = eqTrans (bellmanPairStepSpec q3 (idxAt 3) (idxAt s2) (f s2))
                (eqCong (MkAffPair (idxAt 4)) (pairIfEq (f s2 < f 3) 3 s2 f))
    in eqTrans (eqCong (bellmanGoAff (q2 ∷ q3 ∷ [])) st1)
         (eqTrans (eqCong (bellmanGoAff (q3 ∷ [])) st2)
           (eqCong (bellmanGoAff []) st3))

  @0 stepModelElBridge :
    Hyper -> Bool ->
    Int -> Int -> Int -> Int ->
    Bool -> Bool -> Bool -> Bool ->
    Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
    El (dN 21) nil stepElCode
  stepModelElBridge h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau spreadT invMad invVel a _ mEl =
    modelToEl {e = cons a nil}
      (stepModelWithPolicyCore h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau spreadT invMad invVel (elToModel {e = cons a nil} mEl))

  record ConnectedSemanticsWitness : Set where
    no-eta-equality
    constructor mkConnWitness
    field
      @0 linOccs       : List Occur
      @0 linProof      : ctxFromOccs linOccs ⊢ :- (○ tensorOfOccs linOccs)
      @0 unifModulus   : Nat
      @0 unifTheorem   : ∀ (p q : Nat -> Bool) ->
                         (∀ k -> LeNat k unifModulus -> p k ≡ q k) ->
                         boundedAffineMarkov unifModulus p ≡ boundedAffineMarkov unifModulus q
      @0 markovBridge  : ∀ (b0 b1 b2 b3 : Bool) ->
                         boundedMarkovListAff (b0 ∷ b1 ∷ b2 ∷ b3 ∷ [])
                         ≡ maybeNatToInt (boundedAffineMarkov 3 (nthBool4 b0 b1 b2 b3))
      @0 bellmanBridge : ∀ (q0 q1 q2 q3 : Int) ->
                         bellmanSelectListAff (q0 ∷ q1 ∷ q2 ∷ q3 ∷ [])
                         ≡ idxAt (bellmanSelectAff 3 (nthInt4 q0 q1 q2 q3))
      @0 elSpec        : El (dN 21) nil stepElCode
      @0 ctWitness     : ∀ (f : Int -> Int) -> Exists Int (\ e -> ∀ x -> Exists Int (\ s -> qStep e x s ≡ halt (f x)))

open ReflectionAudit public

macro
  checkAffineWitness : Name -> Term -> TC ReflUnit
  checkAffineWitness fn hole =
    checkSingleFn fn >>=TC \ occs ->
      quoteTC occs >>=TC \ qOccs ->
        unify hole (def (quote mkAffCert) (arg (arg-info visible (modality relevant quantity-ω)) qOccs ∷ []))

  checkAffineSuite : List Name -> Term -> TC ReflUnit
  checkAffineSuite fns hole =
    checkManyFns fns >>=TC \ occs ->
      quoteTC occs >>=TC \ qOccs ->
        unify hole (def (quote mkAffCert) (arg (arg-info visible (modality relevant quantity-ω)) qOccs ∷ []))

stepModelWithPolicy :
  @0 ConnectedSemanticsWitness ->
  Hyper -> Bool ->
  Int -> Int -> Int -> Int ->
  Bool -> Bool -> Bool -> Bool ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model -> Model
stepModelWithPolicy _ h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau spreadT invMad invVel m =
  stepModelWithPolicyCore h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau spreadT invMad invVel m

{-# COMPILE AGDA2HS stepModelWithPolicy #-}

@0 stepModelRawWitness : Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))
stepModelRawWitness = checkAffineWitness stepModelRaw

@0 learnerSuiteAffProof : Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))
learnerSuiteAffProof = checkAffineSuite
  ( quote absIntAff
  ∷ quote maxIntAff
  ∷ quote boolOrAff
  ∷ quote normalizeDenominatorQ26
  ∷ quote reciprocalNewtonStepQ26
  ∷ quote reciprocalQ26
  ∷ quote quantmoid4Q26
  ∷ quote spreadCosQ26
  ∷ quote clampQ26
  ∷ quote padeExpQ26
  ∷ quote noisyParameterQ26
  ∷ quote lognormalTimeQ26
  ∷ quote integerMadNormPairQ26
  ∷ quote quantileMaeGradientQ26
  ∷ quote duelingExpectedAdvantage4
  ∷ quote recurrentInputQ26
  ∷ quote absAff
  ∷ quote monusAff
  ∷ quote reluAff
  ∷ quote qmulAff
  ∷ quote bdivAff
  ∷ quote whbfPairAff
  ∷ quote qm4Aff
  ∷ quote qm4GeLUAff
  ∷ quote splitBool2
  ∷ quote splitBool4
  ∷ quote splitBool8
  ∷ quote magStreamStepAff
  ∷ quote dupFuel
  ∷ quote addFuel
  ∷ quote mulFuel
  ∷ quote powFuel
  ∷ quote initModel
  ∷ quote qm4Same
  ∷ quote qm4GeLUSame
  ∷ quote magStep4
  ∷ quote stepModelRaw
  ∷ quote boundedMarkovGoAff
  ∷ quote boundedMarkovListAff
  ∷ quote bellmanPairStep
  ∷ quote bellmanGoAff
  ∷ quote bellmanSelectListAff
  ∷ quote rolloutListAff
  ∷ quote rollout3Aff
  ∷ quote stepModelWithPolicyCore
  ∷ quote stepModelWithPolicy
  ∷ [] )

@0 learnerSuiteWitness : ConnectedSemanticsWitness
learnerSuiteWitness =
  mkConnWitness
    (Exists.val learnerSuiteAffProof)
    (Exists.prf learnerSuiteAffProof)
    3
    (boundedMarkovUnifCont 3)
    boundedMarkov4Bridge
    bellman4Bridge
    (stepModelElBridge champHyper True 0 0 0 0 False False False False 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1)
    canonCT

stepModelConnected :
  Hyper -> Bool ->
  Int -> Int -> Int -> Int ->
  Bool -> Bool -> Bool -> Bool ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model -> Model
stepModelConnected h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau spreadT invMad invVel m =
  stepModelWithPolicy learnerSuiteWitness h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau spreadT invMad invVel m

@0 stepModelConnectedAffProof : Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))
stepModelConnectedAffProof = checkAffineWitness stepModelConnected

{-# COMPILE AGDA2HS stepModelConnected #-}

@0 stepTrajectoryDC :
  (stepFn : Model -> Model) ->
  (m0 : Model) ->
  Exists (Nat -> Model) (\ seqFn -> AffPair (seqFn zero ≡ m0) (∀ n -> seqFn (suc n) ≡ stepFn (seqFn n)))
stepTrajectoryDC stepFn m0 = dcNat (\ cur nxt -> nxt ≡ stepFn cur) m0 (\ cur -> witness (stepFn cur) refl)

@0 connectedRolloutDC :
  (h : Hyper) -> (l2Coupled : Bool) ->
  (q0 q1 q2 q3 : Int) ->
  (b0 b1 b2 b3 : Bool) ->
  (x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau spreadT invMad invVel : Int) ->
  (m0 : Model) ->
  Exists (Nat -> Model)
    (\ seqFn -> AffPair (seqFn zero ≡ m0)
      (∀ n -> seqFn (suc n) ≡ stepModelConnected h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau spreadT invMad invVel (seqFn n)))
connectedRolloutDC h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau spreadT invMad invVel m0 =
  stepTrajectoryDC (stepModelConnected h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau spreadT invMad invVel) m0

@0 connectedTailStableDC :
  (inv : Model -> Set) ->
  (h : Hyper) -> (l2Coupled : Bool) ->
  (q0 q1 q2 q3 : Int) ->
  (b0 b1 b2 b3 : Bool) ->
  (x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau spreadT invMad invVel : Int) ->
  (m0 : Model) ->
  inv m0 ->
  (∀ m -> inv m -> inv (stepModelConnected h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau spreadT invMad invVel m)) ->
  ∀ n -> inv (Exists.val (connectedRolloutDC h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau spreadT invMad invVel m0) n)
connectedTailStableDC inv h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau spreadT invMad invVel m0 initOk stepOk n =
  let stepFn = stepModelConnected h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau spreadT invMad invVel
      dcCert = stepTrajectoryDC stepFn m0
  in inductiveInvariantDC inv stepFn m0 initOk stepOk
       (Exists.val dcCert)
       (AffPair.affFst (Exists.prf dcCert))
       (AffPair.affSnd (Exists.prf dcCert))
       n
