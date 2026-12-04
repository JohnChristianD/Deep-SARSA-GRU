{-# OPTIONS
--erasure
--rewriting
--confluence-check
--no-eta-equality
--no-projection-like
--exact-split
--no-fast-reduce
--with-K
--no-infer-absurd-clauses
#-}

module FullCoupled.CanonicalLearnerMonolith where

open import Agda.Primitive using (Level ; lzero ; lsuc ; _⊔_) public
open import Agda.Builtin.Equality.Rewrite public
open import Agda.Builtin.Reflection public
  using
    ( Name; primQNameEquality; primShowQName
    ; Visibility; visible; hidden; instance′
    ; Relevance; relevant; irrelevant
    ; ArgInfo; arg-info; Arg; arg
    ; Modality; modality; Quantity; quantity-0; quantity-ω
    ; Abs
    ; Term; var; con; def; lam; pat-lam; lit; meta; unknown; agda-sort
    ; Clause; clause; absurd-clause
    ; Definition; function; data-type; record-type; data-cons; axiom; prim-fun
    ; ErrorPart; strErr
    ; TC; bindTC; returnTC; unify; typeError; quoteTC; getDefinition; getType
    )
  renaming (Type to ReflType; abs to reflAbs; pi to reflPi)
import Agda.Builtin.Reflection as Refl
open import Agda.Builtin.Sigma public using (Σ) renaming (_,_ to _Σ,_)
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
  hsBangApp : ∀ {@0 a b : Set} -> (a -> b) -> a -> b
  hsSeq     : ∀ {@0 a b : Set} -> a -> b -> b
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

withAffPair : ∀ {@0 a b c : Set} -> AffPair a b -> (a -> b -> c) -> c
withAffPair (MkAffPair x y) k = k x y

{-# COMPILE AGDA2HS AffPair #-}
{-# COMPILE AGDA2HS withAffPair #-}

-- ============================================================================
-- PART II. DEMARCATED METATHEORY MODULE (IMPREDICATIVITY + BEND AFFINE WALL)
--   1. Depth-Stratified Set0 Codes + TypeTopology-style Impredicative Resizing
--   2. Erased (@0) Synthetic CT + Computational Confluent SMN + Inductive DDC
--   3. Trebor-Huang agda-linear Core + El Bridge
--   4. Inductive Intuitionistic Tail-Stability Witness over DDC/DC Trajectories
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

  postulate
    _↦_ : {i j : Level}{A : Set i}{B : Set j} → A → B → Set (i ⊔ j)

  {-# BUILTIN REWRITE _↦_ #-}

  postulate
    @0 resize        : {i j : Level} → Set i → Set j
    @0 resize-id     : {i j : Level} {X : Set i} → resize {i} {j} X ↦ X
    @0 resize-in     : {i j : Level} {X : Set i} → X → resize {i} {j} X
    @0 resize-in-id  : {i j : Level} {X : Set i} (x : X) → resize-in {i} {j} {X} x ↦ x
    @0 resize-out    : {i j : Level} {X : Set i} → resize {i} {j} X → X
    @0 resize-out-id : {i j : Level} {X : Set i} (r : resize {i} {j} X) → resize-out {i} {j} {X} r ↦ r

  {-# REWRITE resize-id #-}
  {-# REWRITE resize-in-id #-}
  {-# REWRITE resize-out-id #-}

  postulate
    qStep : Nat -> Nat -> Nat -> StepRes
    qSmn  : Nat -> Nat -> Nat
    qPair : Nat -> Nat -> Nat

  RunsTo : Nat -> Nat -> Nat -> Set
  RunsTo e x v = Exists Nat (\ fuel -> qStep e x fuel ≡ halt v)

  postulate
    @0 qStepStationary :
      ∀ e x fuel₁ fuel₂ v ->
      LeNat fuel₁ fuel₂ ->
      qStep e x fuel₁ ≡ halt v ->
      qStep e x fuel₂ ≡ halt v

    qStepZero    : ∀ e x -> qStep e x zero ↦ pending
    qStepSmnRule : ∀ e idx x fuel -> qStep (qSmn e idx) x (suc fuel) ↦ qStep e (qPair idx x) fuel

    @0 canonCT :
      ∀ (f : Nat -> Nat) ->
      Exists Nat (\ e -> ∀ x -> RunsTo e x (f x))

  {-# REWRITE qStepZero qStepSmnRule #-}

  pending≢halt : ∀ {v} -> pending ≡ halt v -> Bot
  pending≢halt ()

  botElim : ∀ {@0 a : Set} -> Bot -> a
  botElim ()

  qStepSmn :
    ∀ e idx x v ->
    AffPair
      (RunsTo (qSmn e idx) x v ->
       RunsTo e (qPair idx x) v)
      (RunsTo e (qPair idx x) v ->
       RunsTo (qSmn e idx) x v)
  qStepSmn e idx x v = MkAffPair fwd bwd
    where
      fwd : RunsTo (qSmn e idx) x v -> RunsTo e (qPair idx x) v
      fwd p with Exists.val p | Exists.prf p
      ... | zero  | eq = botElim (pending≢halt eq)
      ... | suc k | eq = witness k eq

      bwd : RunsTo e (qPair idx x) v -> RunsTo (qSmn e idx) x v
      bwd p = witness (suc (Exists.val p)) (Exists.prf p)

  record CanonicalLearnerSemantics : Set where
    no-eta-equality
    constructor mkCanonicalLearnerSemantics
    field
      @0 semanticsStationary :
        ∀ e x fuel₁ fuel₂ v ->
        LeNat fuel₁ fuel₂ ->
        qStep e x fuel₁ ≡ halt v ->
        qStep e x fuel₂ ≡ halt v
      semanticsSMN :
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

  ddcNat : ∀ {X : Nat -> Set} (r : ∀ n -> X n -> X (suc n) -> Set) (x0 : X zero) ->
           (∀ n (x : X n) -> Exists (X (suc n)) (\ y -> r n x y)) ->
           Exists (∀ n -> X n) (\ seqFn -> AffPair (seqFn zero ≡ x0) (∀ n -> r n (seqFn n) (seqFn (suc n))))
  ddcNat {X} r x0 step = witness seqFn (MkAffPair refl prfStep)
    where
      seqFn : ∀ n -> X n
      seqFn zero    = x0
      seqFn (suc n) = Exists.val (step n (seqFn n))

      prfStep : ∀ n -> r n (seqFn n) (seqFn (suc n))
      prfStep n = Exists.prf (step n (seqFn n))

  dcNat : ∀ {a : Set} (r : a -> a -> Set) (x0 : a) ->
          (∀ x -> Exists a (\ y -> r x y)) ->
          Exists (Nat -> a) (\ seqFn -> AffPair (seqFn zero ≡ x0) (∀ n -> r (seqFn n) (seqFn (suc n))))
  dcNat {a} r x0 step = ddcNat {X = \ _ -> a} (\ _ -> r) x0 (\ _ -> step)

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
-- ============================================================================

data CotExpr : Set where
  cotZero : CotExpr
  cotOne  : CotExpr
  cotVar  : Nat -> CotExpr
  cotAdd  : CotExpr -> CotExpr -> CotExpr
  cotMul  : CotExpr -> CotExpr -> CotExpr

postulate
  @0 cotAddZeroL : ∀ x -> cotAdd cotZero x ↦ x
  @0 cotAddZeroR : ∀ x -> cotAdd x cotZero ↦ x
  @0 cotMulZeroL : ∀ x -> cotMul cotZero x ↦ cotZero
  @0 cotMulZeroR : ∀ x -> cotMul x cotZero ↦ cotZero
  @0 cotMulOneL  : ∀ x -> cotMul cotOne x ↦ x

{-# REWRITE cotAddZeroL cotAddZeroR cotMulZeroL cotMulZeroR cotMulOneL #-}

withPair : ∀ {@0 a : Set} -> (Int × Int) -> (Int -> Int -> a) -> a
withPair (x , y) k = k x y

split2 : ∀ {@0 a : Set} -> Int -> (Int -> Int -> a) -> a
split2 x k = withPair (dupInt x) k

split3 : ∀ {@0 a : Set} -> Int -> (Int -> Int -> Int -> a) -> a
split3 x k =
  split2 x (\ x0 x12 ->
    split2 x12 (\ x1 x2 -> k x0 x1 x2))

split4 : ∀ {@0 a : Set} -> Int -> (Int -> Int -> Int -> Int -> a) -> a
split4 x k =
  split2 x (\ x01 x23 ->
    split2 x01 (\ x0 x1 ->
      split2 x23 (\ x2 x3 -> k x0 x1 x2 x3)))

split5 : ∀ {@0 a : Set} -> Int -> (Int -> Int -> Int -> Int -> Int -> a) -> a
split5 x k =
  split2 x (\ x01 x24 ->
    split2 x01 (\ x0 x1 ->
      split3 x24 (\ x2 x3 x4 -> k x0 x1 x2 x3 x4)))

split6 : ∀ {@0 a : Set} -> Int -> (Int -> Int -> Int -> Int -> Int -> Int -> a) -> a
split6 x k =
  split2 x (\ x02 x35 ->
    split3 x02 (\ x0 x1 x2 ->
      split3 x35 (\ x3 x4 x5 -> k x0 x1 x2 x3 x4 x5)))

split7 : ∀ {@0 a : Set} -> Int -> (Int -> Int -> Int -> Int -> Int -> Int -> Int -> a) -> a
split7 x k =
  split2 x (\ x02 x36 ->
    split3 x02 (\ x0 x1 x2 ->
      split4 x36 (\ x3 x4 x5 x6 -> k x0 x1 x2 x3 x4 x5 x6)))

split8 : ∀ {@0 a : Set} -> Int -> (Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> a) -> a
split8 x k =
  split2 x (\ x03 x47 ->
    split4 x03 (\ x0 x1 x2 x3 ->
      split4 x47 (\ x4 x5 x6 x7 -> k x0 x1 x2 x3 x4 x5 x6 x7)))

@0 split2Spec : ∀ {@0 a : Set} (x : Int) (k : Int -> Int -> a) -> split2 x k ≡ k x x
split2Spec x k = eqSubst (\ p -> withPair p k ≡ k x x) (eqSym (dupIntSpec x)) refl

@0 split3Spec : ∀ {@0 a : Set} (x : Int) (k : Int -> Int -> Int -> a) -> split3 x k ≡ k x x x
split3Spec x k =
  eqTrans
    (split2Spec x (\ x0 x12 -> split2 x12 (\ x1 x2 -> k x0 x1 x2)))
    (split2Spec x (\ x1 x2 -> k x x1 x2))

@0 split4Spec : ∀ {@0 a : Set} (x : Int) (k : Int -> Int -> Int -> Int -> a) -> split4 x k ≡ k x x x x
split4Spec x k =
  eqTrans
    (split2Spec x (\ x01 x23 -> split2 x01 (\ x0 x1 -> split2 x23 (\ x2 x3 -> k x0 x1 x2 x3))))
    (eqTrans
      (split2Spec x (\ x0 x1 -> split2 x (\ x2 x3 -> k x0 x1 x2 x3)))
      (split2Spec x (\ x2 x3 -> k x x x2 x3)))

@0 split5Spec : ∀ {@0 a : Set} (x : Int) (k : Int -> Int -> Int -> Int -> Int -> a) -> split5 x k ≡ k x x x x x
split5Spec x k =
  eqTrans
    (split2Spec x (\ x01 x24 -> split2 x01 (\ x0 x1 -> split3 x24 (\ x2 x3 x4 -> k x0 x1 x2 x3 x4))))
    (eqTrans
      (split2Spec x (\ x0 x1 -> split3 x (\ x2 x3 x4 -> k x0 x1 x2 x3 x4)))
      (split3Spec x (\ x2 x3 x4 -> k x x x2 x3 x4)))

@0 split6Spec : ∀ {@0 a : Set} (x : Int) (k : Int -> Int -> Int -> Int -> Int -> Int -> a) -> split6 x k ≡ k x x x x x x
split6Spec x k =
  eqTrans
    (split2Spec x (\ x02 x35 -> split3 x02 (\ x0 x1 x2 -> split3 x35 (\ x3 x4 x5 -> k x0 x1 x2 x3 x4 x5))))
    (eqTrans
      (split3Spec x (\ x0 x1 x2 -> split3 x (\ x3 x4 x5 -> k x0 x1 x2 x3 x4 x5)))
      (split3Spec x (\ x3 x4 x5 -> k x x x x3 x4 x5)))

@0 split7Spec : ∀ {@0 a : Set} (x : Int) (k : Int -> Int -> Int -> Int -> Int -> Int -> Int -> a) -> split7 x k ≡ k x x x x x x x
split7Spec x k =
  eqTrans
    (split2Spec x (\ x02 x36 -> split3 x02 (\ x0 x1 x2 -> split4 x36 (\ x3 x4 x5 x6 -> k x0 x1 x2 x3 x4 x5 x6))))
    (eqTrans
      (split3Spec x (\ x0 x1 x2 -> split4 x (\ x3 x4 x5 x6 -> k x0 x1 x2 x3 x4 x5 x6)))
      (split4Spec x (\ x3 x4 x5 x6 -> k x x x x3 x4 x5 x6)))

@0 split8Spec : ∀ {@0 a : Set} (x : Int) (k : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> a) -> split8 x k ≡ k x x x x x x x x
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

record ParamState : Set where
  no-eta-equality; pattern
  constructor MkParam
  field
    pWeight pTrace pVel : Int
open ParamState public

withParam : ∀ {@0 a : Set} -> ParamState -> (Int -> Int -> Int -> a) -> a
withParam (MkParam w e v) k = k w e v

{-# COMPILE AGDA2HS ParamState #-}
{-# COMPILE AGDA2HS withParam #-}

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
qm4Aff q1a q1b q1c q1d q1e x0 x1 x2 x3 x4 _ x6 =
  let ax0 = absAff x0
      ax1 = absAff x2
      d0  = hsSelectInt (ax0 < q1a) (absAff x1) q1b - q1c
      d1  = hsSelectInt (ax1 < q1d) (absAff x3) q1e - 67108864
      sq  = hsShiftR (d0 * d1) 27
  in split2 x4 (\ x4a x4b ->
       let sign = hsSelectInt (0 < x4a) (0 - 1) 1
           bias = hsSelectInt (0 < x4b) 67108864 x6
       in bias + sign * sq)

qm4GeLUAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4GeLUAff q1a q1b q1c q1d q1e sh x0 x1 x2 x3 x4 x5 x6 =
  qmulAff sh x0 (qm4Aff q1a q1b q1c q1d q1e x1 x2 x3 x4 x5 x6 0)

bitLenStepAff : Int -> Int -> Int -> (Int × Int)
bitLenStepAff sh x acc =
  split2 sh (\ sh0 sh1 ->
    split2 x (\ x0 x1 ->
      split2 (hsSelectInt (0 < hsShiftR x0 sh0) sh1 0) (\ b0 b1 ->
        (hsShiftR x1 b0 , acc + b1))))

bitLenPos62Aff : Int -> Int
bitLenPos62Aff d =
  withPair (bitLenStepAff 32 d 1) (\ x0 a0 ->
    withPair (bitLenStepAff 16 x0 a0) (\ x1 a1 ->
      withPair (bitLenStepAff 8 x1 a1) (\ x2 a2 ->
        withPair (bitLenStepAff 4 x2 a2) (\ x3 a3 ->
          withPair (bitLenStepAff 2 x3 a3) (\ x4 a4 ->
            withPair (bitLenStepAff 1 x4 a4) (\ _ a5 -> a5))))))

nrStep30Aff : Int -> Int -> Int
nrStep30Aff m y =
  split2 y (\ y0 y1 ->
    let my = hsShiftR (m * y0) 30
    in hsShiftR (y1 * (hsShiftL 2 30 - my)) 30)

divClzNrAff : Int -> Int -> Int -> Int
divClzNrAff num s0 denom =
  split2 (hsMaxInt denom 1) (\ d0 d1 ->
    split4 (bitLenPos62Aff d0) (\ bl0 bl1 bl2 bl3 ->
      let shL = hsMaxInt (30 - bl0) 0
          shR = hsMaxInt (bl1 - 30) 0
      in split2 d1 (\ d1a d1b ->
           split5 (hsSelectInt (bl2 < 31) (hsShiftL d1a shL) (hsShiftR d1b shR)) (\ m0 m1 m2 m3 m4 ->
             let y0 = hsShiftL 3 30 - hsShiftL m0 1
                 y1 = nrStep30Aff m1 y0
                 y2 = nrStep30Aff m2 y1
                 y3 = nrStep30Aff m3 y2
                 y4 = nrStep30Aff m4 y3
             in split2 num (\ n0 n1 ->
                  let absN = absAff n0
                      sgn  = hsSelectInt (n1 < 0) (0 - 1) 1
                      rsh  = 30 + bl3 - s0
                  in split3 rsh (\ r0 r1 r2 ->
                       split2 (absN * y4) (\ p0 p1 ->
                         let rshL = hsMaxInt (0 - r0) 0
                             rshR = hsMaxInt r1 0
                             mag  = hsSelectInt (r2 < 0) (hsShiftL p0 rshL) (hsShiftR p1 rshR)
                         in sgn * mag)))))))

invSqrtStep30Aff : Int -> Int -> Int
invSqrtStep30Aff m y =
  split3 y (\ y0 y1 y2 ->
    let y2q = hsShiftR (y0 * y1) 30
        my2 = hsShiftR (m * y2q) 30
    in hsShiftR (y2 * (hsShiftL 3 30 - my2)) 31)

invSqrtClzNrAff : Int -> Int -> Int
invSqrtClzNrAff sh xQ26 =
  split2 (hsMaxInt xQ26 1) (\ x0 x1 ->
    split2 sh (\ sh0 sh1 ->
      let eEven = hsShiftL (hsShiftR ((bitLenPos62Aff x0 - 1 - sh0) + 1) 1) 1
      in split2 eEven (\ ee0 ee1 ->
           split3 (4 - ee0) (\ sft0 sft1 sft2 ->
             split2 x1 (\ x1a x1b ->
               let m = hsSelectInt (sft0 < 0) (hsShiftR x1a (hsMaxInt (0 - sft1) 0)) (hsShiftL x1b (hsMaxInt sft2 0))
               in split6 m (\ m0 m1 m2 m3 m4 m5 ->
                    let y0 = hsShiftL 3 29 - hsShiftR m0 1
                        y1 = invSqrtStep30Aff m1 y0
                        y2 = invSqrtStep30Aff m2 y1
                        y3 = invSqrtStep30Aff m3 y2
                        y4 = invSqrtStep30Aff m4 y3
                        y5 = invSqrtStep30Aff m5 y4
                    in split3 (4 + hsShiftR ee1 1 + (26 - sh1)) (\ r0 r1 r2 ->
                         split2 y5 (\ ya yb ->
                           hsSelectInt (r0 < 0) (hsShiftL ya (hsMaxInt (0 - r1) 0)) (hsShiftR yb (hsMaxInt r2 0))))))))))

qm4Same : Int -> Int -> Int
qm4Same q1 v6 =
  split5 q1 (\ q1a q1b q1c q1d q1e ->
    split6 v6 (\ a b c d e f ->
      qm4Aff q1a q1b q1c q1d q1e a b c d e f 0))

qtanhSame : Int -> Int -> Int
qtanhSame q1 v6 =
  split2 q1 (\ q1m q1s ->
    hsShiftL (qm4Same q1m v6) 1 - q1s)

qm4GeLUSame : Int -> Int -> Int -> Int
qm4GeLUSame q1 s v7 =
  split5 q1 (\ q1a q1b q1c q1d q1e ->
    split7 v7 (\ a b c d e f g ->
      qm4GeLUAff q1a q1b q1c q1d q1e s a b c d e f g))

qcosPiAff : Int -> Int -> Int -> Int
qcosPiAff q1 tauQ26 idxInt =
  split4 q1 (\ q1a q1b q1c q1d ->
    split2 (tauQ26 * idxInt) (\ raw0 raw1 ->
      let u = raw0 - hsShiftL (hsShiftR raw1 27) 27
      in split3 u (\ u0 u1 u2 ->
           let uFold = hsSelectInt (u0 < q1a) u1 (hsShiftL q1b 1 - u2)
               cRaw  = 0 - qtanhSame q1c (hsShiftL uFold 1 - q1d)
           in split3 cRaw (\ c0 c1 c2 ->
                qmulAff 26 52009370 c0 + qmulAff 26 15099494 (qmulAff 26 c1 (absAff c2))))))

coupledL2PairAff : Int -> Int -> Int -> Int -> (Int × Int)
coupledL2PairAff sh eps x0 x1 =
  split2 sh (\ sh0 sh1 ->
    split3 x0 (\ x0a x0b x0c ->
      split3 x1 (\ x1a x1b x1c ->
        let n2 = hsShiftR (x0a * x0b + x1a * x1b) sh0 + eps
        in split2 (invSqrtClzNrAff 26 n2) (\ inv0 inv1 ->
             split2 sh1 (\ sh1a sh1b ->
               (qmulAff sh1a x0c inv0 , qmulAff sh1b x1c inv1))))))

qlogUnitAff : Int -> Int -> Int -> Int
qlogUnitAff q1 pQ26 lnEps =
  split2 q1 (\ q1a q1b ->
    split2 (hsMaxInt pQ26 lnEps) (\ pc0 pc1 ->
      let pUnit = hsSelectInt (pc0 < q1a) pc1 q1b
      in split2 pUnit (\ pu0 pu1 ->
           let k = (bitLenPos62Aff pu0 - 1) - 26
           in split4 k (\ k0 k1 k2 k3 ->
                split2 pu1 (\ pu1a pu1b ->
                  let m = hsSelectInt (k0 < 0) (hsShiftL pu1a (hsMaxInt (0 - k1) 0)) (hsShiftR pu1b (hsMaxInt k2 0))
                  in split2 m (\ ma mb ->
                       let t = divClzNrAff (ma - 67108864) 26 (mb + 67108864)
                       in split4 t (\ t0 t1 t2 t3 ->
                            let tSq = qmulAff 26 t0 t1
                            in split2 tSq (\ t2a t2b ->
                                 let tCub = qmulAff 26 t2 t2a
                                 in split2 tCub (\ t3a t3b ->
                                      let t5  = qmulAff 26 t3a t2b
                                          lnM = hsShiftL (t3 + qmulAff 26 t3b 22369621 + qmulAff 26 t5 13421773) 1
                                      in k3 * 46516244 + lnM)))))))))

quantmoid4max2Aff : Int -> Int -> Int -> Int -> Int -> AffPair (Int × Int) (Int × Int)
quantmoid4max2Aff q1 tempSh lnEps q0 q1v =
  split4 q1 (\ q1a q1b q1c q1d ->
    split2 tempSh (\ ts0 ts1 ->
      split3 lnEps (\ le0 le1 le2 ->
        split2 q0 (\ q0a q0b ->
          split2 q1v (\ q1va q1vb ->
            let m = hsMaxInt q0a q1va
            in split2 m (\ ma mb ->
                 let d0 = hsShiftL (q0b - ma) ts0 + hsShiftR q1a 1
                     d1 = hsShiftL (q1vb - mb) ts1 + hsShiftR q1b 1
                     w0 = hsMaxInt (qm4Same q1c d0) le0
                     w1 = hsMaxInt (qm4Same q1d d1) le1
                 in split2 w0 (\ w0a w0b ->
                      let z   = w0a + w1
                          pi0 = divClzNrAff w0b 26 z
                      in split3 pi0 (\ p0a p0b p0c ->
                           split2 le2 (\ le2a le2b ->
                             split2 (67108864 - p0a) (\ p1a p1b ->
                               let lp0 = qlogUnitAff 67108864 p0b le2a
                                   lp1 = qlogUnitAff 67108864 p1a le2b
                               in MkAffPair (p0c , p1b) (lp0 , lp1)))))))))))

minLstmMonoidComposeAff : Int -> Int -> Int -> Int -> Int -> (Int × Int)
minLstmMonoidComposeAff sh a1 b1 a2 b2 =
  split2 sh (\ sh0 sh1 ->
    split2 a2 (\ a2a a2b ->
      (qmulAff sh0 a2a a1 , qmulAff sh1 a2b b1 + b2)))

pullMulAff : Int -> Int -> Int -> Int -> (Int × Int)
pullMulAff sh dy a b =
  split2 sh (\ sh0 sh1 ->
    split2 dy (\ dy0 dy1 ->
      (qmulAff sh0 dy0 b , qmulAff sh1 dy1 a)))

pullQm4Aff : Int -> Int -> Int -> Int -> Int -> Int
pullQm4Aff sh q1a q1b dy z0 z1 =
  qmulAff sh dy (monusAff q1a q1b (absAff z0) (absAff z1))

pullHuberPinAff : Int -> Int -> Int -> Int -> Int -> Int
pullHuberPinAff sh ts5Pct td tau omTau =
  split3 td (\ td0 td1 td2 ->
    split2 (hsSelectInt (0 < td0) tau (0 - omTau)) (\ pin0 pin1 ->
      hsSelectInt (absAff td1 < ts5Pct) (qmulAff sh pin0 (absAff td2 * 20)) pin1))

streamStepParamAff :
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  ParamState -> Int -> Int ->
  @0 (optCtx ⊢ :- (○ (↓ (↑ 𝟙)))) ->
  ParamState
streamStepParamAff s0 s1 s2 s3 gammaLam betaQ l2Decay lr eps (MkParam w e v) grad delta _ =
  split2 s1 (\ s1a s1b ->
    split2 s2 (\ s2a s2b ->
      split2 s3 (\ s3a s3b ->
        split2 delta (\ d0 d1 ->
          split2 w (\ wDecay wUpd ->
            let eNext = qmulAff s1a gammaLam e + grad
            in split2 eNext (\ eA eB ->
                 let deltaE = qmulAff s2a d0 eA
                 in split2 deltaE (\ de0 de1 ->
                      let vNext = hsMaxInt (qmulAff s1b betaQ v) (absAff de0)
                      in split2 vNext (\ vDen vState ->
                           let denom  = hsMaxInt (vDen + eps) 1
                               scaleW = qmulAff s3a l2Decay (qmulAff s3b (absAff d1 + 4194304) wDecay)
                               normG  = divClzNrAff (de1 - scaleW) s0 denom
                               wNext  = wUpd + qmulAff s2b lr normG
                           in MkParam wNext eB vState))))))))

{-# COMPILE AGDA2HS absAff #-}
{-# COMPILE AGDA2HS monusAff #-}
{-# COMPILE AGDA2HS reluAff #-}
{-# COMPILE AGDA2HS qmulAff #-}
{-# COMPILE AGDA2HS bdivAff #-}
{-# COMPILE AGDA2HS whbfPairAff #-}
{-# COMPILE AGDA2HS qm4Aff #-}
{-# COMPILE AGDA2HS qm4GeLUAff #-}
{-# COMPILE AGDA2HS bitLenStepAff #-}
{-# COMPILE AGDA2HS bitLenPos62Aff #-}
{-# COMPILE AGDA2HS nrStep30Aff #-}
{-# COMPILE AGDA2HS divClzNrAff #-}
{-# COMPILE AGDA2HS invSqrtStep30Aff #-}
{-# COMPILE AGDA2HS invSqrtClzNrAff #-}
{-# COMPILE AGDA2HS qm4Same #-}
{-# COMPILE AGDA2HS qtanhSame #-}
{-# COMPILE AGDA2HS qm4GeLUSame #-}
{-# COMPILE AGDA2HS qcosPiAff #-}
{-# COMPILE AGDA2HS coupledL2PairAff #-}
{-# COMPILE AGDA2HS qlogUnitAff #-}
{-# COMPILE AGDA2HS quantmoid4max2Aff #-}
{-# COMPILE AGDA2HS minLstmMonoidComposeAff #-}
{-# COMPILE AGDA2HS pullMulAff #-}
{-# COMPILE AGDA2HS pullQm4Aff #-}
{-# COMPILE AGDA2HS pullHuberPinAff #-}
{-# COMPILE AGDA2HS streamStepParamAff #-}

data Model : Set where
  MkModel :
    ParamState -> ParamState -> ParamState -> ParamState ->
    ParamState -> ParamState -> ParamState -> ParamState ->
    Int -> Int ->
    Model

{-# COMPILE AGDA2HS Model #-}

initModel : Hyper -> Int -> Model
initModel _ s0 =
  split8 s0 (\ a b c d e f g h ->
    MkModel
      (MkParam a 0 0) (MkParam b 0 0) (MkParam c 0 0) (MkParam d 0 0)
      (MkParam e 0 0) (MkParam f 0 0) (MkParam g 0 0) (MkParam h 0 0)
      0 0)

stepModelRaw :
  Hyper -> Model ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model
stepModelRaw
  (MkHyper q1 sh _ _ horizon lrSh betaQ l2Keep epsQ lnEps ts5Pct gammaQ munchSh tempSh noisySh)
  (MkModel k0P k1P wiP wigP wfgP wogP vwP awP c _)
  x0 x1 eIn eOut r3 tau qIdx =
  withParam k0P  (\ k0  ke0  kv0  ->
  withParam k1P  (\ k1  ke1  kv1  ->
  withParam wiP  (\ wi  wei  wiv  ->
  withParam wigP (\ wig weig wigv ->
  withParam wfgP (\ wfg wefg wfgv ->
  withParam wogP (\ wog weog wogv ->
  withParam vwP  (\ vw  ve   vwv  ->
  withParam awP  (\ aw  ae   awv  ->
  split8 sh (\ sA sB sC sD sE sF sG sMag ->
  split8 sMag (\ sm0 sm1 sm2 sm3 sm4 sm5 sm6 sm7 ->
  split8 q1 (\ q1a q1b q1c q1d q1e q1f q1g q1h ->
  split2 q1g (\ q1g0 q1g2 ->
  split6 q1g2 (\ q1i0 q1i1 q1f0 q1f1 q1o0 q1o1 ->
  split8 betaQ (\ b0 b1 b2 b3 b4 b5 b6 b7 ->
  split8 (q1h - l2Keep) (\ d0 d1 d2 d3 d4 d5 d6 d7 ->
  split8 epsQ (\ iv0 iv1 iv2 iv3 iv4 iv5 iv6 iv7 ->
  split3 (hsShiftR q1a lrSh) (\ lrA lrB lr2raw ->
  split6 (hsShiftR lr2raw 1) (\ lr2a lr2b lr2c lr2d lr2e lr2f ->
  split2 gammaQ (\ gm0 gm1 ->
  split8 (qmulAff sG gm0 (hsShiftL (hsShiftR (horizon + 67108864) 1) 0)) (\ gl0 gl1 gl2 gl3 gl4 gl5 gl6 gl7 ->
  split2 x0 (\ x0a x0b ->
  split2 x1 (\ x1a x1b ->
  withPair (whbfPairAff x0a x1a x0b x1b) (\ wx0 wx1 ->
  split3 sA (\ sA0 sA1 sA2 ->
  split3 iv0 (\ iv0a iv0b iv0c ->
  withPair (coupledL2PairAff sA0 iv0a wx0 wx1) (\ nx0 nx1 ->
  split3 nx0 (\ nx0a nx0b nx0c ->
  split2 nx1 (\ nx1a nx1b ->
  split3 k0 (\ k0a k0b k0c ->
  split3 k1 (\ k1a k1b k1c ->
  split6 (qmulAff sA1 k1a (qmulAff sA2 k0a nx0a)) (\ f0a f0b f0c f0d f0e f0f ->
  split2 (qmulAff sB k1b (qmulAff 26 k0b nx1a)) (\ f1a _ ->
  split2 wi (\ wia wib ->
  let candIn = hsShiftR (f0a - f1a) 1
  in split2 candIn (\ ci0 ci1 ->
       let cCand = qtanhSame q1g0 (qmulAff 26 wia ci0)
       in split2 cCand (\ cc0 cc1 ->
            split2 wig (\ wiga wigb ->
            split2 wfg (\ wfga wfgb ->
            split2 wog (\ woga wogb ->
            split3 (qmulAff 26 wiga f0b) (\ igP0 igP1 igP2 ->
            split3 (qmulAff 26 wfga f0c) (\ fgP0 fgP1 fgP2 ->
            split3 (qmulAff 26 woga f0d) (\ ogP0 ogP1 ogP2 ->
            split4 lnEps (\ le0 le1 le2 le3 ->
            let igRaw = hsMaxInt (qm4Same q1b igP0) le0
                fgRaw = hsMaxInt (qm4Same q1c fgP0) le1
            in split2 igRaw (\ igRa igRb ->
               split2 fgRaw (\ fgRa fgRb ->
               let gateSum = fgRa + igRa + le2
               in split2 gateSum (\ gs0 gs1 ->
                    let fgNorm = divClzNrAff fgRb 26 gs0
                        igNorm = divClzNrAff igRb 26 gs1
                        ogAct  = qm4Same q1d ogP0
                    in split2 igNorm (\ igNa igNb ->
                       split2 ogAct (\ ogAa ogAb ->
                       split2 c (\ ca cb ->
                       withPair (minLstmMonoidComposeAff 26 fgNorm (qmulAff 26 igNa cc0) 67108864 0) (\ aMon _ ->
                       let cNext = qmulAff 26 aMon ca + qmulAff 26 igNb cc1
                       in split4 cNext (\ cn0 cn1 cn2 cn3 ->
                            let hNext = qm4GeLUSame q1e 26 (qmulAff 26 ogAa cn0)
                            in split4 hNext (\ hn0 hn1 hn2 hn3 ->
                                 withPair (coupledL2PairAff 26 iv0b hn0 cn1) (\ hnL2 _ ->
                                 split3 tau (\ tau0 tau1 tau2 ->
                                 let cosT = qcosPiAff q1f tau0 qIdx
                                 in split2 cosT (\ cosTa cosTb ->
                                      let cosM = 67108864 + reluAff cosTa cosTb
                                      in split2 cosM (\ cosM0 cosM1 ->
                                           split4 (qmulAff 26 hnL2 cosM0) (\ hIqn0 hIqn1 hIqn2 hIqn3 ->
                                           split3 vw (\ vwa vwb vwc ->
                                           split3 aw (\ awa awb awc ->
                                           let vEst = qmulAff 26 vwa hIqn0
                                               aEst = qmulAff 26 awa hIqn1
                                           in split2 vEst (\ ve0 ve1 ->
                                              split2 aEst (\ ae0 ae1 ->
                                              let noisyTerm = hsShiftR (qmulAff 26 hn1 (qmulAff 26 eIn eOut)) noisySh
                                                  q0 = ve0 + ae0 + noisyTerm
                                                  q1Out = ve1 - ae1
                                              in split3 q0 (\ q0a q0b q0c ->
                                                 split2 q1Out (\ q1Oa q1Ob ->
                                                 withAffPair (quantmoid4max2Aff 67108864 tempSh le3 q0a q1Oa) (\ piPair lpPair ->
                                                 withPair piPair (\ pi0 pi1 ->
                                                 withPair lpPair (\ lp0 lp1 ->
                                                 split2 lp0 (\ lp0a lp0b ->
                                                 split3 munchSh (\ ms0 ms1 ms2 ->
                                                 let munchBonus = hsShiftR (hsMaxInt lp0a (0 - 67108864)) ms0
                                                     rMunch = r3 + munchBonus
                                                     vSoft  = qmulAff 26 pi0 (q0b - hsShiftR lp0b ms1) + qmulAff 26 pi1 (q1Ob - hsShiftR lp1 ms2)
                                                 in split2 (rMunch + qmulAff 26 gm1 vSoft - q0c) (\ td0 td1 ->
                                                    split8 td0 (\ tdA tdB tdC tdD tdE tdF tdG tdH ->
                                                    let dk = pullHuberPinAff sC ts5Pct td1 tau1 (67108864 - tau2)
                                                    in split3 dk (\ dk0 dk1 dk2 ->
                                                         let dHiqn = qmulAff sD (qmulAff sE dk0 (vwb + awb)) cosM1
                                                         in split2 dHiqn (\ dH0 dH1 ->
                                                              let dOg = pullQm4Aff sF q1o0 q1o1 dH1 ogP1 ogP2
                                                                  dC  = qmulAff 26 dH0 ogAb
                                                              in split3 dC (\ dC0 dC1 dC2 ->
                                                                   let dCand = qmulAff 26 dC0 67108864
                                                                       dIg   = pullQm4Aff 26 q1i0 q1i1 dC1 igP1 igP2
                                                                       dFg   = pullQm4Aff 26 q1f0 q1f1 (qmulAff 26 dC2 cb) fgP1 fgP2
                                                                   in split3 dCand (\ dCa dCb dCc ->
                                                                        let gWi  = qmulAff 26 dCa ci1
                                                                            gK0  = qmulAff 26 dCb nx0b
                                                                            gK1  = qmulAff 26 (qmulAff 26 dCc nx0c) nx1b
                                                                            gVw  = qmulAff 26 dk1 hIqn2
                                                                            gAw  = qmulAff 26 dk2 hIqn3
                                                                            gWig = qmulAff 26 dIg f0e
                                                                            gWfg = qmulAff 26 dFg f0f
                                                                            gWog = qmulAff 26 dOg cn2
                                                                            k0N  = streamStepParamAff sm0 26 26 26 gl0 b0 d0 lr2a iv0c (MkParam k0c ke0 kv0) gK0 tdA optCert
                                                                            k1N  = streamStepParamAff sm1 26 26 26 gl1 b1 d1 lr2b iv1  (MkParam k1c ke1 kv1) gK1 tdB optCert
                                                                            wiN  = streamStepParamAff sm2 26 26 26 gl2 b2 d2 lr2c iv2  (MkParam wib wei wiv) gWi tdC optCert
                                                                            wigN = streamStepParamAff sm3 26 26 26 gl3 b3 d3 lr2d iv3  (MkParam wigb weig wigv) gWig tdD optCert
                                                                            wfgN = streamStepParamAff sm4 26 26 26 gl4 b4 d4 lr2e iv4  (MkParam wfgb wefg wfgv) gWfg tdE optCert
                                                                            wogN = streamStepParamAff sm5 26 26 26 gl5 b5 d5 lr2f iv5  (MkParam wogb weog wogv) gWog tdF optCert
                                                                            vwN  = streamStepParamAff sm6 26 26 26 gl6 b6 d6 lrA  iv6  (MkParam vwc ve vwv) gVw tdG optCert
                                                                            awN  = streamStepParamAff sm7 26 26 26 gl7 b7 d7 lrB  iv7  (MkParam awc ae awv) gAw tdH optCert
                                                                        in hsSeq hn2 (MkModel k0N k1N wiN wigN wfgN wogN vwN awN cn3 hn3))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

{-# COMPILE AGDA2HS initModel #-}
{-# COMPILE AGDA2HS stepModelRaw #-}

-- ============================================================================
-- PART IV. BEND-WALL STRICT GLOBAL AFFINE REFLECTION CHECKER & ENTRYPOINT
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

  isForbiddenDeadRef : Name -> Bool
  isForbiddenDeadRef nm =
    primQNameEquality nm (quote resize) ||
    primQNameEquality nm (quote resize-in) ||
    primQNameEquality nm (quote resize-out) ||
    primQNameEquality nm (quote resize-id) ||
    primQNameEquality nm (quote resize-in-id) ||
    primQNameEquality nm (quote resize-out-id) ||
    primQNameEquality nm (quote _↦_) ||
    primQNameEquality nm (quote El) ||
    primQNameEquality nm (quote elZero) ||
    primQNameEquality nm (quote elInt) ||
    primQNameEquality nm (quote elArr) ||
    primQNameEquality nm (quote elProd) ||
    primQNameEquality nm (quote elVar) ||
    primQNameEquality nm (quote elAll) ||
    primQNameEquality nm (quote Not) ||
    primQNameEquality nm (quote Bot) ||
    primQNameEquality nm (quote Exists) ||
    primQNameEquality nm (quote LeNat) ||
    primQNameEquality nm (quote StepRes) ||
    primQNameEquality nm (quote RunsTo) ||
    primQNameEquality nm (quote qStep) ||
    primQNameEquality nm (quote qSmn) ||
    primQNameEquality nm (quote qPair) ||
    primQNameEquality nm (quote qStepZero) ||
    primQNameEquality nm (quote qStepSmnRule) ||
    primQNameEquality nm (quote qStepStationary) ||
    primQNameEquality nm (quote canonCT) ||
    primQNameEquality nm (quote pending≢halt) ||
    primQNameEquality nm (quote botElim) ||
    primQNameEquality nm (quote qStepSmn) ||
    primQNameEquality nm (quote CanonicalLearnerSemantics) ||
    primQNameEquality nm (quote canonicalLearnerSemantics) ||
    primQNameEquality nm (quote ddcNat) ||
    primQNameEquality nm (quote dcNat) ||
    primQNameEquality nm (quote inductiveInvariantDC) ||
    primQNameEquality nm (quote bellmanSelectAff) ||
    primQNameEquality nm (quote hsQuot) ||
    primQNameEquality nm (quote hsRem) ||
    primQNameEquality nm (quote mkAffCert) ||
    primQNameEquality nm (quote optCert) ||
    primQNameEquality nm (quote CotExpr) ||
    primQNameEquality nm (quote cotZero) ||
    primQNameEquality nm (quote cotOne) ||
    primQNameEquality nm (quote cotVar) ||
    primQNameEquality nm (quote cotAdd) ||
    primQNameEquality nm (quote cotMul) ||
    primQNameEquality nm (quote cotAddZeroL) ||
    primQNameEquality nm (quote cotAddZeroR) ||
    primQNameEquality nm (quote cotMulZeroL) ||
    primQNameEquality nm (quote cotMulZeroR) ||
    primQNameEquality nm (quote cotMulOneL)

  isQuantityRuntime : Quantity -> Bool
  isQuantityRuntime quantity-0 = False
  isQuantityRuntime quantity-ω = True

  isRuntimeArg : ArgInfo -> Bool
  isRuntimeArg (arg-info _ (modality _ q)) = isQuantityRuntime q

  isVisibleArg : ArgInfo -> Bool
  isVisibleArg (arg-info visible _)   = True
  isVisibleArg (arg-info hidden _)    = False
  isVisibleArg (arg-info instance′ _) = False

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

  revAcc : ∀ {@0 A : Set} -> List A -> List A -> List A
  revAcc acc []       = acc
  revAcc acc (x ∷ xs) = revAcc (x ∷ acc) xs

  reverseList : ∀ {@0 A : Set} -> List A -> List A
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
  ...   | False = (□ ∷ occs , (okRest && natEq c zero , remCs))
  ...   | True  = ((if natEq c (suc zero) then ■ else □) ∷ occs , (okRest && natLe c (suc zero) , remCs))

  isPrimitiveCopyBoundary : Name -> Bool
  isPrimitiveCopyBoundary fn = primQNameEquality fn (quote split2)

  mutual
    auditDotTerm : Term -> Bool
    auditDotTerm (var _ es)                       = auditDotElims es
    auditDotTerm (con c es)                       = not (isForbiddenRawDup c) && not (isForbiddenDeadRef c) && auditDotElims es
    auditDotTerm (def f es)                       = not (isForbiddenRawDup f) && not (isForbiddenDeadRef f) && auditDotElims es
    auditDotTerm (lam _ (reflAbs _ b))            = auditDotTerm b
    auditDotTerm (pat-lam cs es)                  = auditDotElims es && auditDotClauses cs
    auditDotTerm (reflPi (arg _ d) (reflAbs _ c)) = auditDotTerm d && auditDotTerm c
    auditDotTerm (agda-sort _)                    = True
    auditDotTerm (lit _)                          = True
    auditDotTerm (meta _ _)                       = False
    auditDotTerm unknown                          = False

    auditDotElims : List (Arg Term) -> Bool
    auditDotElims [] = True
    auditDotElims (arg _ t ∷ es) = auditDotTerm t && auditDotElims es

    auditDotClauses : List Clause -> Bool
    auditDotClauses [] = True
    auditDotClauses (absurd-clause _ ps ∷ cs) = auditPatterns ps && auditDotClauses cs
    auditDotClauses (clause _ ps t ∷ cs) = auditPatterns ps && auditDotTerm t && auditDotClauses cs

    auditPattern : Refl.Pattern -> Bool
    auditPattern (Refl.con c ps) = not (isForbiddenRawDup c) && not (isForbiddenDeadRef c) && auditPatterns ps
    auditPattern (Refl.dot t)    = auditDotTerm t
    auditPattern (Refl.var _)    = True
    auditPattern (Refl.lit _)    = True
    auditPattern (Refl.proj _)   = False
    auditPattern (Refl.absurd _) = True

    auditPatterns : List (Arg Refl.Pattern) -> Bool
    auditPatterns [] = True
    auditPatterns (arg _ p ∷ ps) = auditPattern p && auditPatterns ps

    auditTermVec : Bool -> Term -> (List Nat × Bool)
    auditTermVec _ (var x es) =
      let (ec , ok) = auditElimsVec False es
      in (incAt x ec , ok)
    auditTermVec _ (con c es) =
      let (ec , ok) = auditElimsVec False es
      in (ec , ok && not (isForbiddenRawDup c) && not (isForbiddenDeadRef c))
    auditTermVec allowDup (def f es) =
      if allowDup && primQNameEquality f (quote withPair)
        then auditCopyPairSpine es
        else
          let (ec , ok) = auditElimsVec False es
          in (ec , ok && not (isForbiddenRawDup f) && not (isForbiddenDeadRef f))
    auditTermVec _ (lam _ (reflAbs _ body)) =
      popLam0 (auditTermVec False body)
    auditTermVec _ (pat-lam [] es) =
      let (ec , _) = auditElimsVec False es
      in (ec , False)
    auditTermVec _ (pat-lam (c ∷ cs) es) =
      let (ec , eok) = auditElimsVec False es
          (cc , cok) = auditClausesVec False (c ∷ cs)
      in (vecAdd ec cc , eok && cok)
    auditTermVec _ (lit _)       = ([] , True)
    auditTermVec _ (meta _ _)    = ([] , False)
    auditTermVec _ unknown       = ([] , False)
    auditTermVec _ (reflPi _ _)  = ([] , False)
    auditTermVec _ (agda-sort _) = ([] , False)

    auditCopyPairSpine : List (Arg Term) -> (List Nat × Bool)
    auditCopyPairSpine [] = ([] , False)
    auditCopyPairSpine (arg info term ∷ es) with isRuntimeArg info
    ... | False = auditCopyPairSpine es
    ... | True with isVisibleArg info
    ...   | False = ([] , False)
    ...   | True =
      let (c1 , ok1) = auditCopyArgument term
          (c2 , ok2) = auditElimsVec False es
      in (vecAdd c1 c2 , ok1 && ok2)

    auditCopyArgument : Term -> (List Nat × Bool)
    auditCopyArgument (def f (a ∷ es)) =
      let (ec , ok) = auditElimsVec False (a ∷ es)
      in (ec , ok && isForbiddenRawDup f)
    auditCopyArgument (def _ [])    = ([] , False)
    auditCopyArgument (var _ _)     = ([] , False)
    auditCopyArgument (con _ _)     = ([] , False)
    auditCopyArgument (lam _ _)     = ([] , False)
    auditCopyArgument (pat-lam _ _) = ([] , False)
    auditCopyArgument (lit _)       = ([] , False)
    auditCopyArgument (meta _ _)    = ([] , False)
    auditCopyArgument unknown       = ([] , False)
    auditCopyArgument (reflPi _ _)  = ([] , False)
    auditCopyArgument (agda-sort _) = ([] , False)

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
    auditClausesVec allowDup (absurd-clause _ ps ∷ cs) =
      let (ccs , cok) = auditClausesVec allowDup cs
      in (ccs , auditPatterns ps && cok)
    auditClausesVec allowDup (clause tel ps body ∷ cs) =
      let pok                    = auditPatterns ps
          (bcs , bok)            = auditTermVec allowDup body
          (_ , (inOk , outerCs)) = peelTel (reverseList tel) bcs
          (ccs , cok)            = auditClausesVec allowDup cs
      in (vecMax outerCs ccs , pok && bok && inOk && cok)

  mergeOcc : Occur -> Occur -> Occur
  mergeOcc □ □ = □
  mergeOcc □ ■ = ■
  mergeOcc ■ □ = ■
  mergeOcc ■ ■ = ■

  lubOccs : List Occur -> List Occur -> (List Occur × Bool)
  lubOccs []       []       = ([] , True)
  lubOccs []       (_ ∷ _)  = ([] , False)
  lubOccs (_ ∷ _)  []       = ([] , False)
  lubOccs (x ∷ xs) (y ∷ ys) =
    let (zs , ok) = lubOccs xs ys
    in (mergeOcc x y ∷ zs , ok)

  auditClauseBody : Bool -> List (Σ ReflString (\ _ -> Arg ReflType)) -> List (Arg Refl.Pattern) -> Term -> (List Occur × Bool)
  auditClauseBody allowDup tel ps body =
    let pok                 = auditPatterns ps
        (bcs , bok)         = auditTermVec allowDup body
        (occs , (inOk , _)) = peelTel (reverseList tel) bcs
    in (reverseList occs , pok && bok && inOk)

  auditTopClausesAcc : Bool -> List Occur -> List Clause -> (List Occur × Bool)
  auditTopClausesAcc _ acc [] = (acc , True)
  auditTopClausesAcc allowDup acc (absurd-clause _ ps ∷ cs) =
    let (res , ok) = auditTopClausesAcc allowDup acc cs
    in (res , auditPatterns ps && ok)
  auditTopClausesAcc allowDup acc (clause tel ps body ∷ cs) =
    let (o1 , ok1)  = auditClauseBody allowDup tel ps body
        (m , okM)   = lubOccs acc o1
        (res , okR) = auditTopClausesAcc allowDup m cs
    in (res , ok1 && okM && okR)

  auditTopClauses : Bool -> List Clause -> (List Occur × Bool)
  auditTopClauses _ [] = ([] , False)
  auditTopClauses allowDup (absurd-clause _ ps ∷ cs) =
    let (res , ok) = auditTopClauses allowDup cs
    in (res , auditPatterns ps && ok)
  auditTopClauses allowDup (clause tel ps body ∷ cs) =
    let (o1 , ok1)  = auditClauseBody allowDup tel ps body
        (res , okR) = auditTopClausesAcc allowDup o1 cs
    in (res , ok1 && okR)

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
    refsTerm (con c es) = c ∷ refsElims es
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

    refsPat : Refl.Pattern -> List Name
    refsPat (Refl.con c ps) = c ∷ refsPats ps
    refsPat (Refl.dot t)    = refsTerm t
    refsPat (Refl.var _)    = []
    refsPat (Refl.lit _)    = []
    refsPat (Refl.proj f)   = f ∷ []
    refsPat (Refl.absurd _) = []

    refsPats : List (Arg Refl.Pattern) -> List Name
    refsPats [] = []
    refsPats (arg _ p ∷ ps) = appendNames (refsPat p) (refsPats ps)

    refsClauses : List Clause -> List Name
    refsClauses [] = []
    refsClauses (absurd-clause _ ps ∷ cs) = appendNames (refsPats ps) (refsClauses cs)
    refsClauses (clause _ ps body ∷ cs) =
      appendNames (refsPats ps) (appendNames (refsTerm body) (refsClauses cs))

  trustedAxiom : Name -> Bool
  trustedAxiom nm =
    primQNameEquality nm (quote hsShiftR) ||
    primQNameEquality nm (quote hsShiftL) ||
    primQNameEquality nm (quote hsBangApp) ||
    primQNameEquality nm (quote hsSeq) ||
    primQNameEquality nm (quote hsSelectInt) ||
    primQNameEquality nm (quote hsAbsInt) ||
    primQNameEquality nm (quote hsMaxInt)

  trustedPrimitive : Name -> Bool
  trustedPrimitive nm =
    primQNameEquality nm (quote Number.fromNat) ||
    primQNameEquality nm (quote Haskell.Prelude.Num._+_) ||
    primQNameEquality nm (quote Haskell.Prelude.Num._-_) ||
    primQNameEquality nm (quote Haskell.Prelude.Num._*_) ||
    primQNameEquality nm (quote Haskell.Prelude.Ord._<_) ||
    primQNameEquality nm (quote Haskell.Prelude.Ord._<=_) ||
    primQNameEquality nm (quote _+_) ||
    primQNameEquality nm (quote _-_) ||
    primQNameEquality nm (quote _*_) ||
    primQNameEquality nm (quote _<_ ) ||
    primQNameEquality nm (quote _<=_) ||
    primQNameEquality nm (quote _||_) ||
    primQNameEquality nm (quote _&&_)

  trustedType : Name -> Bool
  trustedType nm =
    primQNameEquality nm (quote Int) ||
    primQNameEquality nm (quote Agda.Primitive.Level)

  trustedUniverse : Name -> Bool
  trustedUniverse nm =
    primQNameEquality nm (quote Agda.Primitive.lzero) ||
    primQNameEquality nm (quote Agda.Primitive.lsuc) ||
    primQNameEquality nm (quote Agda.Primitive._⊔_)

  trustedInstance : Name -> Bool
  trustedInstance nm =
    primQNameEquality nm (quote Haskell.Prelude.iNumInt) ||
    primQNameEquality nm (quote Haskell.Prelude.iNumberInt) ||
    primQNameEquality nm (quote Haskell.Prelude.iEqInt) ||
    primQNameEquality nm (quote Haskell.Prelude.iOrdInt)

  isLeafAllowed : Name -> Name -> Bool
  isLeafAllowed owner fn =
    trustedAxiom fn ||
    trustedPrimitive fn ||
    trustedType fn ||
    trustedUniverse fn ||
    trustedInstance fn ||
    (isPrimitiveCopyBoundary owner && primQNameEquality fn (quote dupInt))

  countName : Name -> List Name -> Nat
  countName _ [] = zero
  countName target (fn ∷ fns) =
    natAdd
      (if primQNameEquality target fn then suc zero else zero)
      (countName target fns)

  checkDupPolicy : Name -> List Name -> Bool
  checkDupPolicy owner refs =
    if isPrimitiveCopyBoundary owner
      then natEq (countName (quote dupInt) refs) (suc zero)
      else natEq (countName (quote dupInt) refs) zero

  isVarTerm : Term -> Bool
  isVarTerm (var _ [])      = True
  isVarTerm (var _ (_ ∷ _)) = False
  isVarTerm (con _ _)       = False
  isVarTerm (def _ _)       = False
  isVarTerm (lam _ _)       = False
  isVarTerm (pat-lam _ _)   = False
  isVarTerm (reflPi _ _)    = False
  isVarTerm (agda-sort _)   = False
  isVarTerm (lit _)         = False
  isVarTerm (meta _ _)      = False
  isVarTerm unknown         = False

  isZeroSort : Refl.Sort -> Bool
  isZeroSort (Refl.set t)       = isVarTerm t
  isZeroSort (Refl.lit zero)    = True
  isZeroSort (Refl.lit (suc _)) = False
  isZeroSort (Refl.prop _)      = False
  isZeroSort (Refl.propLit _)   = False
  isZeroSort (Refl.inf _)       = False
  isZeroSort Refl.unknown       = False

  isSet0Sort : Term -> Bool
  isSet0Sort (agda-sort s) = isZeroSort s
  isSet0Sort (var _ _)     = False
  isSet0Sort (con _ _)     = False
  isSet0Sort (def _ _)     = False
  isSet0Sort (lam _ _)     = False
  isSet0Sort (pat-lam _ _) = False
  isSet0Sort (reflPi _ _)  = False
  isSet0Sort (lit _)       = False
  isSet0Sort (meta _ _)    = False
  isSet0Sort unknown       = False

  mutual
    auditValType : Term -> Bool
    auditValType (var _ es)                       = auditValTypeArgs es
    auditValType (def d es)                       = not (isForbiddenDeadRef d) && auditValTypeArgs es
    auditValType (reflPi (arg info d) (reflAbs _ c)) with isRuntimeArg info
    ... | False = auditValType c
    ... | True  = auditValType d && auditValType c
    auditValType (lam _ (reflAbs _ b))            = auditValType b
    auditValType (con _ _)                        = False
    auditValType (pat-lam _ _)                    = False
    auditValType (agda-sort _)                    = False
    auditValType (lit _)                          = False
    auditValType (meta _ _)                       = False
    auditValType unknown                          = False

    auditValTypeArgs : List (Arg Term) -> Bool
    auditValTypeArgs [] = True
    auditValTypeArgs (arg info t ∷ es) =
      if isRuntimeArg info
        then auditValType t && auditValTypeArgs es
        else auditValTypeArgs es

    refsValType : Term -> List Name
    refsValType (var _ es)                       = refsTypeArgs es
    refsValType (def d es)                       = d ∷ refsTypeArgs es
    refsValType (con c es)                       = c ∷ refsTypeArgs es
    refsValType (reflPi (arg info d) (reflAbs _ c)) with isRuntimeArg info
    ... | False = refsValType c
    ... | True  = appendNames (refsValType d) (refsValType c)
    refsValType (lam _ (reflAbs _ b))            = refsValType b
    refsValType (pat-lam _ _)                    = []
    refsValType (agda-sort _)                    = []
    refsValType (lit _)                          = []
    refsValType (meta _ _)                       = []
    refsValType unknown                          = []

    refsTypeArgs : List (Arg Term) -> List Name
    refsTypeArgs [] = []
    refsTypeArgs (arg info t ∷ es) =
      if isRuntimeArg info
        then appendNames (refsValType t) (refsTypeArgs es)
        else refsTypeArgs es

    refsPolType : ReflType -> List Name
    refsPolType (reflPi (arg info d) (reflAbs _ c)) with isRuntimeArg info
    ... | False = refsPolType c
    ... | True  =
      if not (isVisibleArg info) && isSet0Sort d
        then refsPolType c
        else appendNames (refsValType d) (refsPolType c)
    refsPolType (var _ es)            = refsTypeArgs es
    refsPolType (def d es)            = d ∷ refsTypeArgs es
    refsPolType (con c es)            = c ∷ refsTypeArgs es
    refsPolType (lam _ (reflAbs _ b)) = refsValType b
    refsPolType (pat-lam _ _)         = []
    refsPolType (agda-sort _)         = []
    refsPolType (lit _)               = []
    refsPolType (meta _ _)            = []
    refsPolType unknown               = []

  auditPolType : ReflType -> Bool
  auditPolType (reflPi (arg info d) (reflAbs _ c)) with isRuntimeArg info
  ... | False = auditPolType c
  ... | True  = ((not (isVisibleArg info) && isSet0Sort d) || auditValType d) && auditPolType c
  auditPolType (var _ es)            = auditValTypeArgs es
  auditPolType (def d es)            = not (isForbiddenDeadRef d) && auditValTypeArgs es
  auditPolType (lam _ (reflAbs _ b)) = auditValType b
  auditPolType (con _ _)             = False
  auditPolType (pat-lam _ _)         = False
  auditPolType (agda-sort _)         = False
  auditPolType (lit _)               = False
  auditPolType (meta _ _)            = False
  auditPolType unknown               = False

  auditSingleFn : Name -> TC (List Occur × List Name)
  auditSingleFn fn =
    Agda.Builtin.Reflection.withReconstructed True (getDefinition fn)
      >>=TC \ d -> caseDef d
    where
      caseDef : Definition -> TC (List Occur × List Name)
      caseDef (function cs) =
        Agda.Builtin.Reflection.withReconstructed True (getType fn)
          >>=TC \ ty ->
            let (occs , affineOK) = auditTopClauses (isPrimitiveCopyBoundary fn) cs
                refs = appendNames (refsClauses cs) (refsPolType ty)
                dupOK = checkDupPolicy fn refs
                polOK = auditPolType ty
            in if not dupOK then
                 typeError
                   ( strErr "Affine copy policy violation in "
                   ∷ strErr (primShowQName fn)
                   ∷ strErr ": forbidden dupInt outside split2"
                   ∷ [] )
               else if not polOK then
                 typeError
                   ( strErr "Bend live/dead or polarized type wall violation in "
                   ∷ strErr (primShowQName fn)
                   ∷ [] )
               else if not affineOK then
                 typeError
                   ( strErr "Affine violation in "
                   ∷ strErr (primShowQName fn)
                   ∷ strErr ": binder duplication, copattern, dead ref, runtime Pi/Sort, or meta"
                   ∷ [] )
               else returnTC (occs , refs)
      caseDef (data-type _ cs) =
        if isForbiddenDeadRef fn
          then typeError (strErr "Forbidden dead datatype in affine closure: " ∷ strErr (primShowQName fn) ∷ [])
          else returnTC ([] , cs)
      caseDef (record-type c _) =
        if isForbiddenDeadRef fn
          then typeError (strErr "Forbidden dead record in affine closure: " ∷ strErr (primShowQName fn) ∷ [])
          else returnTC ([] , (c ∷ []))
      caseDef (data-cons d _) =
        Agda.Builtin.Reflection.withReconstructed True (getType fn)
          >>=TC \ ty ->
            if isForbiddenDeadRef d || not (auditPolType ty)
              then typeError (strErr "Dead or invalid constructor in affine closure: " ∷ strErr (primShowQName fn) ∷ [])
              else returnTC ([] , (d ∷ refsPolType ty))
      caseDef axiom =
        if trustedAxiom fn || trustedType fn then returnTC ([] , []) else
          typeError (strErr "Untrusted axiom in affine closure: " ∷ strErr (primShowQName fn) ∷ [])
      caseDef prim-fun =
        if trustedPrimitive fn then returnTC ([] , []) else
          typeError (strErr "Untrusted primitive in affine closure: " ∷ strErr (primShowQName fn) ∷ [])

  filterUnseen : Name -> List Name -> List Name -> List Name
  filterUnseen _ _ [] = []
  filterUnseen owner seen (r ∷ rs) =
    if isLeafAllowed owner r || nameMember r seen
      then filterUnseen owner seen rs
      else r ∷ filterUnseen owner (r ∷ seen) rs

  checkClosure : Nat -> List Name -> List Name -> TC ReflUnit
  checkClosure zero _ (_ ∷ _) =
    typeError (strErr "Affine closure traversal exceeded fuel bound" ∷ [])
  checkClosure zero _ [] = returnTC reflTT
  checkClosure (suc _) _ [] = returnTC reflTT
  checkClosure (suc fuel) seen (fn ∷ queue) =
    if nameMember fn seen then checkClosure fuel seen queue
    else if isLeafAllowed fn fn then checkClosure fuel (fn ∷ seen) queue
    else
      auditSingleFn fn >>=TC \ (_ , refs) ->
        let nextSeen = fn ∷ seen
            newQueue = appendNames (filterUnseen fn nextSeen refs) queue
        in checkClosure fuel nextSeen newQueue

open ReflectionAudit public

macro
  checkAffineFn : List Name -> Name -> Term -> TC ReflUnit
  checkAffineFn manifest fn hole =
    checkClosure 1024 [] (fn ∷ manifest) >>TC
      (auditSingleFn fn >>=TC \ (occs , _) ->
        quoteTC occs >>=TC \ qOccs ->
          unify hole (def (quote mkAffCert) (arg (arg-info visible (modality relevant quantity-ω)) qOccs ∷ [])))

@0 learnerRuntimeManifest : List Name
learnerRuntimeManifest =
    quote if_then_else_
  ∷ quote withPair
  ∷ quote withParam
  ∷ quote withAffPair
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
  ∷ quote absAff
  ∷ quote monusAff
  ∷ quote reluAff
  ∷ quote qmulAff
  ∷ quote bdivAff
  ∷ quote whbfPairAff
  ∷ quote qm4Aff
  ∷ quote qm4GeLUAff
  ∷ quote bitLenStepAff
  ∷ quote bitLenPos62Aff
  ∷ quote nrStep30Aff
  ∷ quote divClzNrAff
  ∷ quote invSqrtStep30Aff
  ∷ quote invSqrtClzNrAff
  ∷ quote qm4Same
  ∷ quote qtanhSame
  ∷ quote qm4GeLUSame
  ∷ quote qcosPiAff
  ∷ quote coupledL2PairAff
  ∷ quote qlogUnitAff
  ∷ quote quantmoid4max2Aff
  ∷ quote minLstmMonoidComposeAff
  ∷ quote pullMulAff
  ∷ quote pullQm4Aff
  ∷ quote pullHuberPinAff
  ∷ quote streamStepParamAff
  ∷ quote initModel
  ∷ quote stepModelRaw
  ∷ quote champHyper
  ∷ []

stepModelConnected :
  (@0 semantics : CanonicalLearnerSemantics) ->
  Hyper ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model -> Model
stepModelConnected _ h x0 x1 eIn eOut r3 tau qIdx m =
  stepModelRaw h m x0 x1 eIn eOut r3 tau qIdx

@0 stepModelConnectedAffProof : Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))
stepModelConnectedAffProof = checkAffineFn learnerRuntimeManifest stepModelConnected

{-# COMPILE AGDA2HS stepModelConnected #-}

stepTrajectoryDC :
  (stepFn : Model -> Model) ->
  (m0 : Model) ->
  Exists (Nat -> Model)
    (\ seqFn -> AffPair (seqFn zero ≡ m0)
      (∀ n -> seqFn (suc n) ≡ stepFn (seqFn n)))
stepTrajectoryDC stepFn m0 =
  dcNat (\ cur nxt -> nxt ≡ stepFn cur) m0
    (\ cur -> witness (stepFn cur) refl)

@0 stepTrajectoryBaseRefl :
  ∀ (stepFn : Model -> Model) (m0 : Model) ->
  Exists.val (stepTrajectoryDC stepFn m0) zero ≡ m0
stepTrajectoryBaseRefl _ _ = refl

@0 stepTrajectoryStepRefl :
  ∀ (stepFn : Model -> Model) (m0 : Model) (n : Nat) ->
  Exists.val (stepTrajectoryDC stepFn m0) (suc n) ≡
  stepFn (Exists.val (stepTrajectoryDC stepFn m0) n)
stepTrajectoryStepRefl _ _ _ = refl

connectedRolloutDC :
  (h : Hyper) ->
  (x0 x1 eIn eOut r3 tau qIdx : Int) ->
  (m0 : Model) ->
  Exists (Nat -> Model)
    (\ seqFn -> AffPair (seqFn zero ≡ m0)
      (∀ n -> seqFn (suc n) ≡
        stepModelConnected canonicalLearnerSemantics h
          x0 x1 eIn eOut r3 tau qIdx (seqFn n)))
connectedRolloutDC h x0 x1 eIn eOut r3 tau qIdx m0 =
  stepTrajectoryDC
    (stepModelConnected canonicalLearnerSemantics h x0 x1 eIn eOut r3 tau qIdx)
    m0

@0 connectedTailStableDC :
  (inv : Model -> Set) ->
  (h : Hyper) ->
  (x0 x1 eIn eOut r3 tau qIdx : Int) ->
  (m0 : Model) ->
  inv m0 ->
  (∀ m -> inv m -> inv
    (stepModelConnected canonicalLearnerSemantics h
      x0 x1 eIn eOut r3 tau qIdx m)) ->
  ∀ n -> inv (Exists.val
    (connectedRolloutDC h x0 x1 eIn eOut r3 tau qIdx m0) n)
connectedTailStableDC inv h x0 x1 eIn eOut r3 tau qIdx m0 initOk stepOk n =
  let stepFn = stepModelConnected canonicalLearnerSemantics h x0 x1 eIn eOut r3 tau qIdx
      dcCert = stepTrajectoryDC stepFn m0
  in inductiveInvariantDC inv stepFn m0 initOk stepOk
       (Exists.val dcCert)
       (AffPair.affFst (Exists.prf dcCert))
       (AffPair.affSnd (Exists.prf dcCert))
       n
