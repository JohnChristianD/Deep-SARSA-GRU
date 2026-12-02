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
    ( Name; primQNameEquality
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
open import Haskell.Prelude public

{-# FOREIGN AGDA2HS
import qualified Data.Bits as Bits
import qualified Prelude as RawPrelude
#-}

--------------------------------------------------------------------------------
-- PART I: EXECUTABLE PRIMITIVES, AFFINE SPLITTING, & DATATYPES
--------------------------------------------------------------------------------

postulate
  hsShiftR  : Int -> Int -> Int
  hsShiftL  : Int -> Int -> Int
  hsQuot    : Int -> Int -> Int
  hsRem     : Int -> Int -> Int
  hsBangApp : ∀ {a b : Set} -> (a -> b) -> a -> b
  hsSeq     : ∀ {a b : Set} -> a -> b -> b
  dupInt    : Int -> (Int × Int)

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

withAffPair : ∀ {a b c : Set} -> AffPair a b -> (a -> b -> c) -> c
withAffPair (MkAffPair x y) k = k x y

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
splitBool4 b k =
  splitBool2 b (\ b01 b23 ->
    splitBool2 b01 (\ b0 b1 ->
      splitBool2 b23 (\ b2 b3 -> k b0 b1 b2 b3)))

splitBool8 : ∀ {a : Set} -> Bool -> (Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> a) -> a
splitBool8 b k =
  splitBool2 b (\ b03 b47 ->
    splitBool4 b03 (\ b0 b1 b2 b3 ->
      splitBool4 b47 (\ b4 b5 b6 b7 -> k b0 b1 b2 b3 b4 b5 b6 b7)))

memptyEndo : ∀ {a : Set} -> a -> a
memptyEndo = id

mappendEndo : ∀ {a : Set} -> (a -> a) -> (a -> a) -> a -> a
mappendEndo f g = f ∘ g

record Hyper : Set where
  no-eta-equality; pattern
  constructor MkHyper
  field
    qOne qShift width nQuant horizon lrShift beta l2Keep eps lnEps ts5Pct gamma3 munchShift tempShift noisyShift : Int
open Hyper public

champHyper : Hyper
champHyper = MkHyper 67108864 26 24 11 3 5 66437775 67107840 262144 1048576 3355443 66109128 5 2 4

data Model : Set where
  MkModel :
    Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
    Int -> Int -> Int -> Int -> Int -> Int ->
    Model

data Fuel : Set where
  fZero : Fuel
  fSuc  : Fuel -> Fuel

dupFuel : Fuel -> AffPair Fuel Fuel
dupFuel fZero    = MkAffPair fZero fZero
dupFuel (fSuc n) = withAffPair (dupFuel n) (\ a b -> MkAffPair (fSuc a) (fSuc b))

addFuel : Fuel -> Fuel -> Fuel
addFuel fZero    m = m
addFuel (fSuc n) m = fSuc (addFuel n m)

mulFuel : Fuel -> Fuel -> Fuel
mulFuel fZero    _ = fZero
mulFuel (fSuc n) m = withAffPair (dupFuel m) (\ m0 m1 -> addFuel m0 (mulFuel n m1))

powFuel : Int -> Fuel -> Int
powFuel _ fZero    = 1
powFuel b (fSuc e) = split2 b (\ b0 b1 -> b0 * powFuel b1 e)

record AttackSpec : Set where
  no-eta-equality; pattern
  constructor MkAttackSpec
  field
    atkPMiss atkPHit atkPCrit atkDen atkDHit atkDCrit : Int

withAttackSpec : ∀ {a : Set} -> AttackSpec -> (Int -> Int -> Int -> Int -> Int -> Int -> a) -> a
withAttackSpec (MkAttackSpec pm ph pc den dh dc) k = k pm ph pc den dh dc

dupAttackSpec : AttackSpec -> AffPair AttackSpec AttackSpec
dupAttackSpec (MkAttackSpec pm ph pc den dh dc) =
  split2 pm (\ pm0 pm1 ->
    split2 ph (\ ph0 ph1 ->
      split2 pc (\ pc0 pc1 ->
        split2 den (\ d0 d1 ->
          split2 dh (\ dh0 dh1 ->
            split2 dc (\ dc0 dc1 ->
              MkAffPair (MkAttackSpec pm0 ph0 pc0 d0 dh0 dc0)
                        (MkAttackSpec pm1 ph1 pc1 d1 dh1 dc1)))))))

qmulAff : Int -> Int -> Int -> Int
qmulAff sh a b = hsShiftR (a * b) sh

{-# COMPILE AGDA2HS AffPair #-}
{-# COMPILE AGDA2HS withAffPair #-}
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
{-# COMPILE AGDA2HS Hyper #-}
{-# COMPILE AGDA2HS champHyper #-}
{-# COMPILE AGDA2HS Model #-}
{-# COMPILE AGDA2HS Fuel #-}
{-# COMPILE AGDA2HS dupFuel #-}
{-# COMPILE AGDA2HS addFuel #-}
{-# COMPILE AGDA2HS mulFuel #-}
{-# COMPILE AGDA2HS powFuel #-}
{-# COMPILE AGDA2HS AttackSpec #-}
{-# COMPILE AGDA2HS withAttackSpec #-}
{-# COMPILE AGDA2HS dupAttackSpec #-}
{-# COMPILE AGDA2HS qmulAff #-}

--------------------------------------------------------------------------------
-- PART II: MODULAR ERASED METATHEORY (ZERO RUNTIME EXTRACTION)
--------------------------------------------------------------------------------

module Metatheory where

  postulate
    @0 dupIntSpec : ∀ x -> dupInt x ≡ (x , x)

  @0 eqSym : ∀ {a : Set} {x y : a} -> x ≡ y -> y ≡ x
  eqSym refl = refl

  @0 eqTrans : ∀ {a : Set} {x y z : a} -> x ≡ y -> y ≡ z -> x ≡ z
  eqTrans refl q = q

  @0 eqCong : ∀ {a b : Set} (f : a -> b) {x y : a} -> x ≡ y -> f x ≡ f y
  eqCong _ refl = refl

  @0 eqSubst : ∀ {a : Set} (p : a -> Set) {x y : a} -> x ≡ y -> p x -> p y
  eqSubst _ refl px = px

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

  -- Depth-stratified Set0 codes (consistent with Axiom K & affine discipline)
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

  -- Consistent DNeg-CT + SMN + constructive Nat-DC + TypeTopology selection & uniform continuity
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

  postulate
    @0 qStep    : Int -> Int -> Int -> StepRes
    @0 qSmn     : Int -> Int -> Int
    @0 qPair    : Int -> Int -> Int
    @0 qStepSmn : ∀ e idx x s -> qStep (qSmn e idx) x s ≡ qStep e (qPair idx x) s
    @0 canonCT  : ∀ (f : Int -> Int) ->
                  DNeg (Exists Int (\ e -> ∀ x -> Exists Int (\ s -> qStep e x s ≡ halt (f x))))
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

  -- Faithful Trebor-Huang/agda-linear extended to affine Zeilberger + semantic bridge to El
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

  @0 optCtx : Ctx
  optCtx = (ε ∷ᶜ (○ (↓ (↑ 𝟙)) , ■)) ∷ᶜ (● (↑ 𝟙) , □)

  @0 optIx : optCtx ∋ (○ (↓ (↑ 𝟙)))
  optIx = sVar (zVar {g = ε} {t = ○ (↓ (↑ 𝟙))} {u = ■})

  @0 optCert : optCtx ⊢ :- (○ (↓ (↑ 𝟙)))
  optCert = var optIx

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

  -- Constructive inductive tail-stability framework over Nat-DC rollouts
  record DecoupledL2ContractionSpec (sh l2Keep lr rBound : Int) : Set where
    no-eta-equality
    constructor mkContractionSpec
    field
      @0 coordBound   : Int -> Set
      @0 stepContract : ∀ (w upd : Int) ->
                        coordBound w ->
                        coordBound (qmulAff sh w l2Keep + upd)
      @0 boundWitness : (qmulAff sh rBound l2Keep + lr < rBound + 1) ≡ True

  @0 stepTrajectoryDC :
    (stepFn : Model -> Model) ->
    (m0 : Model) ->
    Exists (Nat -> Model) (\ seqFn -> AffPair (seqFn zero ≡ m0) (∀ n -> seqFn (suc n) ≡ stepFn (seqFn n)))
  stepTrajectoryDC stepFn m0 = dcNat (\ cur nxt -> nxt ≡ stepFn cur) m0 (\ cur -> witness (stepFn cur) refl)

  @0 inductiveTailStability :
    ∀ (stepFn : Model -> Model) (Inv : Model -> Set) (m0 : Model) ->
    Inv m0 ->
    (∀ m -> Inv m -> Inv (stepFn m)) ->
    (traj : Exists (Nat -> Model) (\ seqFn -> AffPair (seqFn zero ≡ m0) (∀ n -> seqFn (suc n) ≡ stepFn (seqFn n)))) ->
    ∀ n -> Inv (Exists.val traj n)
  inductiveTailStability _ Inv _ inv0 _ (witness _ (MkAffPair eq0 _)) zero =
    eqSubst Inv (eqSym eq0) inv0
  inductiveTailStability stepFn Inv m0 inv0 pres traj@(witness seqFn (MkAffPair _ eqStep)) (suc n) =
    eqSubst Inv (eqSym (eqStep n))
      (pres (seqFn n) (inductiveTailStability stepFn Inv m0 inv0 pres traj n))

open Metatheory public

--------------------------------------------------------------------------------
-- PART III: EXECUTABLE AFFINE NEURAL NETWORK (AGDA2HS EXTRACTED)
--------------------------------------------------------------------------------

absAff : Int -> Int -> Int
absAff x0 x1 = (if x0 < 0 then (0 - 1) else 1) * x1

monusAff : Int -> Int -> Int -> Int -> Int
monusAff a0 a1 b0 b1 = if b0 < a0 then a1 - b1 else 0

reluAff : Int -> Int -> Int
reluAff x0 x1 = monusAff x0 x1 0 0

bdivAff : Int -> Int -> Int -> Int
bdivAff num inv30 sh = hsShiftR (num * inv30) sh

whbfPairAff : Int -> Int -> Int -> Int -> (Int × Int)
whbfPairAff x0a x1a x0b x1b = (hsShiftR (x0a + x1a) 1 , hsShiftR (x0b - x1b) 1)

qm4Aff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4Aff q1a q1b q1c q1d q1e x0 x1 x2 x3 x4 x5 x6 =
  let d0 = (if x0 < q1a then x1 else q1b) - q1c
      d1 = (if x2 < q1d then x3 else q1e) - 67108864
      sq = hsShiftR (d0 * d1) 27
  in split3 x4 (\ x4a x4b x4c ->
       split2 x5 (\ x5a x5b ->
         let useSq = if 0 < x4a then 0 < x5a else True
             sign  = if 0 < x4b then (0 - 1) else 1
             bias  = if 0 < x4c then (if 0 < x5b then 67108864 else x6) else 0
         in bias + sign * (if useSq then sq else 0)))

qm4GeLUAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4GeLUAff q1a q1b q1c q1d q1e sh x0 x1 x2 x3 x4 x5 x6 =
  qmulAff sh x0 (qm4Aff q1a q1b q1c q1d q1e x1 x2 x3 x4 x5 x6 0)

-- StreamingOptimizer(lamda=0 for 3-step IQN, delta=1 with TD sign folded into grad):
-- l2Coupled = False: decoupled L2 (l2KeepQ * w + upd) enabling geometric inductive tail-stability
-- l2Coupled = True:  coupled L2 inside u = grad * x - l2DecayQ * w before max_v (preserves |Delta_i| < lr)
magStreamStepAff :
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Bool ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  @0 (optCtx ⊢ :- (○ (↓ (↑ 𝟙)))) ->
  (Int × Int)
magStreamStepAff s0 s1 s2 s3 _ betaQ _ l2KeepQ False w v grad0 x0 grad1 x1 lr inv30 sh _ =
  split2 s1 (\ s1a s1b ->
    split2 (qmulAff s0 grad0 x0) (\ u0a u0b ->
      split2 (absAff u0a u0b) (\ au0 au1 ->
        split2 (qmulAff s1b betaQ v) (\ vb0 vb1 ->
          let u1  = qmulAff s1a grad1 x1
              upd = qmulAff s2 lr (bdivAff u1 inv30 sh)
              wd  = qmulAff s3 w l2KeepQ
              wn  = wd + upd
              vn  = if vb0 < au0 then au1 else vb1
          in (wn , vn)))))
magStreamStepAff s0 s1 s2 s3 s4 betaQ l2DecayQ _ True w v grad0 x0 grad1 x1 lr inv30 sh _ =
  split2 s1 (\ s1a s1b ->
    split3 w (\ w0 w1 w2 ->
      split2 l2DecayQ (\ d0 d1 ->
        let u0 = qmulAff s0 grad0 x0 - qmulAff s3 d0 w0
            u1 = qmulAff s1a grad1 x1 - qmulAff s4 d1 w1
        in split2 u0 (\ u0a u0b ->
             split2 (absAff u0a u0b) (\ au0 au1 ->
               split2 (qmulAff s1b betaQ v) (\ vb0 vb1 ->
                 let upd = qmulAff s2 lr (bdivAff u1 inv30 sh)
                     wn  = w2 + upd
                     vn  = if vb0 < au0 then au1 else vb1
                 in (wn , vn)))))))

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
magStep4 s5 b l2d l2k lc w v g0 x0 g1 x1 lr iv =
  split5 s5 (\ sa sb sc sd se ->
    magStreamStepAff sa sb sc sd se b l2d l2k lc w v g0 x0 g1 x1 lr iv 28 optCert)

stepModelRaw :
  Hyper -> Model -> Bool ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model
stepModelRaw
  (MkHyper q1 sh _ _ _ lrSh betaQ l2KeepQ _ _ _ gammaQ munchSh _ noisySh)
  (MkModel k0 kv0 k1 kv1 wi wiv wig wigv wfg wfgv wog wogv vw vwv aw awv c _)
  l2Coupled
  x0 x1 eIn eOut r3 lpi advM piB vNext aNext mNext tau omTau cosT invMad invVel =
  splitBool8 l2Coupled (\ lc0 lc1 lc2 lc3 lc4 lc5 lc6 lc7 ->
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
        < (r3 + hsShiftR lpi munchSh + qmulAff sE4 gammaQ (vNext + qmulAff sE5 piB (aNext - mNext)))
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
        cNxt3 hNxtC)))))))))))))))))))))))))))))))))))))))))))))))))))))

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
stepModelWithPolicyCore h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel m =
  let aNext = bellmanSelectListAff (q0 ∷ q1 ∷ q2 ∷ q3 ∷ [])
      kSafe = boundedMarkovListAff (b0 ∷ b1 ∷ b2 ∷ b3 ∷ [])
  in mappendEndo memptyEndo
       (\ cur -> stepModelRaw h cur l2Coupled x0 x1 eIn eOut r3 lpi advM (piB + kSafe) vNext aNext mNext tau omTau cosT invMad invVel)
       m

{-# COMPILE AGDA2HS absAff #-}
{-# COMPILE AGDA2HS monusAff #-}
{-# COMPILE AGDA2HS reluAff #-}
{-# COMPILE AGDA2HS bdivAff #-}
{-# COMPILE AGDA2HS whbfPairAff #-}
{-# COMPILE AGDA2HS qm4Aff #-}
{-# COMPILE AGDA2HS qm4GeLUAff #-}
{-# COMPILE AGDA2HS magStreamStepAff #-}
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

--------------------------------------------------------------------------------
-- PART IV: DIAGNOSTIC-ONLY FORTUNE, BERTRAND, PF2E, & 3.5E/PF1E DUEL DP
--------------------------------------------------------------------------------

intEqAff : Int -> Int -> Int -> Int -> Bool
intEqAff a0 a1 b0 b1 = if a0 < b0 then False else not (b1 < a1)

clampAff : Int -> Int -> Int -> Int
clampAff lo hi x =
  split2 lo (\ lo0 lo1 ->
    split2 hi (\ hi0 hi1 ->
      split3 x (\ x0 x1 x2 ->
        if x0 < lo0 then lo1 else (if hi0 < x1 then hi1 else x2))))

pickInt : Bool -> Int -> Int
pickInt False _ = 0
pickInt True  x = x

fortune2dExactPair : Int -> AffPair Int Int
fortune2dExactPair s =
  split3 s (\ sa sb sc ->
    MkAffPair (sb * (4 * sc + 3) - 1) (6 * sa))

fortune2dHalfRoundedBranchless : Int -> AffPair Int Int
fortune2dHalfRoundedBranchless s =
  split4 s (\ sa sb sc sd ->
    let p = hsRem sa 2
    in MkAffPair (2 * sb * sc + 1 - 3 * p) (6 * sd))

stirlingStepList : Int -> Int -> List Int -> List Int
stirlingStepList _ prev [] = prev ∷ []
stirlingStepList j prev (cur ∷ rest) =
  split2 j (\ j0 j1 ->
    split2 cur (\ cur0 cur1 ->
      (j0 * cur0 + prev) ∷ stirlingStepList (j1 + 1) cur1 rest))

stirlingFromPrev : List Int -> List Int
stirlingFromPrev []        = 0 ∷ []
stirlingFromPrev (r0 ∷ rs) = 0 ∷ stirlingStepList 1 r0 rs

stirlingRow : Fuel -> List Int
stirlingRow fZero    = 1 ∷ []
stirlingRow (fSuc m) = stirlingFromPrev (stirlingRow m)

stirlingTail : List Int -> List Int
stirlingTail []       = []
stirlingTail (_ ∷ xs) = xs

gapSumGo : Int -> Int -> Int -> List Int -> Int
gapSumGo _ _ _ [] = 0
gapSumGo k fall s (stK ∷ stRest) =
  split4 k (\ k0 k1 k2 k3 ->
    split2 fall (\ f0 f1 ->
      split2 s (\ s0 s1 ->
        let term     = k0 * hsQuot f0 (k1 + 1) * stK
            nextFall = f1 * (s0 - k2)
        in term + gapSumGo (k3 + 1) nextFall s1 stRest)))

fortuneGapExact : Fuel -> Int -> AffPair Int Int
fortuneGapExact fZero    _ = MkAffPair 0 1
fortuneGapExact (fSuc m) s =
  split4 s (\ s0 s1 s2 s3 ->
    withAffPair (dupFuel m) (\ m0 m1 ->
      let stTail = stirlingTail (stirlingRow (fSuc m0))
          num    = gapSumGo 1 ((s0 + 1) * s1) s2 stTail
          den    = powFuel s3 (fSuc m1)
      in MkAffPair num den))

bertrandMinExact : Fuel -> Int -> AffPair Int Int
bertrandMinExact nAgents sSides =
  split2 sSides (\ s0 s1 ->
    withAffPair (fortuneGapExact nAgents s0) (\ maxNum den ->
      split2 den (\ d0 d1 ->
        MkAffPair ((s1 + 1) * d0 - maxNum) d1)))

pf2eRawDeg : Int -> Int -> Int
pf2eRawDeg x t =
  split3 x (\ x0 x1 x2 ->
    split3 t (\ t0 t1 t2 ->
      if (t0 + 9) < x0 then 3 else (if (t1 - 1) < x1 then 2 else (if (t2 - 10) < x2 then 1 else 0))))

pf2eCountLe : Int -> Int -> Int -> Int -> Int
pf2eCountLe s t bound g =
  split2 s (\ s0 s1 ->
    split2 t (\ t0 t1 ->
      split2 g (\ g0 g1 ->
        split2 (pf2eRawDeg 1 t0) (\ r1a r1b ->
          split2 (g0 + 1) (\ h0 h1 ->
            split2 (pf2eRawDeg s1 t1) (\ rsa rsb ->
              split2 g1 (\ g1a g1b ->
                (clampAff 0 s0 bound)
                  + (if intEqAff r1a r1b h0 h1 then 1 else 0)
                  - (if intEqAff rsa rsb g1a g1b then 1 else 0))))))))

pf2eCountLeExact : Int -> Int -> Int -> Int -> Int
pf2eCountLeExact s t bound g =
  split3 s (\ s0 s1 _ ->
    split3 t (\ t0 t1 _ ->
      split2 g (\ g0 g1 ->
        if s0 < 2
          then let r0 = pf2eRawDeg 1 t0
               in split2 r0 (\ r0a r0b ->
                    let d0 = if 0 < r0a then r0b - 1 else 0
                    in split2 d0 (\ d0a d0b ->
                         let df = if d0a < 3 then d0b + 1 else 3
                         in if g0 < df then 0 else 1))
          else pf2eCountLe s1 t1 bound g1)))

pf2eFortune2Num : Int -> Int -> Int -> Int -> Int -> Int -> Int
pf2eFortune2Num s t w0 w1 w2 w3 =
  split5 s (\ s0 s1 s2 s3 s4 ->
    split6 t (\ t0 t1 t2 t3 t4 t5 ->
      split2 w1 (\ w1a w1b ->
        split2 w2 (\ w2a w2b ->
          split2 w3 (\ w3a w3b ->
            split2 (pf2eCountLeExact s0 t0 (t1 - 10) 0) (\ c1a c1b ->
              split2 (pf2eCountLeExact s1 t2 (t3 - 1) 1) (\ c2a c2b ->
                split2 (pf2eCountLeExact s2 t4 (t5 + 9) 2) (\ c3a c3b ->
                  (s3 * s4 * w3a)
                    - (((w3b - w2a) * c3a * c3b)
                    + ((w2b - w1a) * c2a * c2b)
                    + ((w1b - w0) * c1a * c1b))))))))))

pf2eFortuneFuel : Fuel -> Int -> Int -> Int -> Int -> Int -> Int -> AffPair Int Int
pf2eFortuneFuel mDice s t w0 w1 w2 w3 =
  withAffPair (dupFuel mDice) (\ m0 mf ->
    withAffPair (dupFuel mf) (\ m1 m2 ->
      withAffPair (dupFuel m2) (\ m2a m3 ->
        split4 s (\ s0 s1 s2 s3 ->
          split6 t (\ t0 t1 t2 t3 t4 t5 ->
            split2 w1 (\ w1a w1b ->
              split2 w2 (\ w2a w2b ->
                split2 w3 (\ w3a w3b ->
                  let c0 = powFuel (pf2eCountLeExact s0 t0 (t1 - 10) 0) m0
                      c1 = powFuel (pf2eCountLeExact s1 t2 (t3 - 1) 1) m1
                      c2 = powFuel (pf2eCountLeExact s2 t4 (t5 + 9) 2) m2a
                      sm = powFuel s3 m3
                  in split2 sm (\ sm0 sm1 ->
                       MkAffPair
                         (sm0 * w3a - ((w3b - w2a) * c2 + (w2b - w1a) * c1 + (w1b - w0) * c0))
                         sm1)))))))))

pf2eSingleNumScaled : Int -> Int -> Int -> Int -> Int -> Int -> Int
pf2eSingleNumScaled s t w0 w1 w2 w3 =
  split5 s (\ s0 s1 s2 s3 s4 ->
    split6 t (\ t0 t1 t2 t3 t4 t5 ->
      split2 w1 (\ w1a w1b ->
        split2 w2 (\ w2a w2b ->
          split2 w3 (\ w3a w3b ->
            let d1 = pf2eCountLeExact s0 t0 (t1 - 10) 0
                d2 = pf2eCountLeExact s1 t2 (t3 - 1) 1
                d3 = pf2eCountLeExact s2 t4 (t5 + 9) 2
            in s3 * ((s4 * w3a) - (((w3b - w2a) * d3) + ((w2b - w1a) * d2) + ((w1b - w0) * d1))))))))

pf2eFortuneBeatsBonus : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Bool
pf2eFortuneBeatsBonus s t b w0 w1 w2 w3 =
  split2 s (\ s0 s1 ->
    split2 t (\ t0 t1 ->
      split2 w0 (\ w0a w0b ->
        split2 w1 (\ w1a w1b ->
          split2 w2 (\ w2a w2b ->
            split2 w3 (\ w3a w3b ->
              pf2eSingleNumScaled s1 (t1 - b) w0b w1b w2b w3b
                < pf2eFortune2Num s0 t0 w0a w1a w2a w3a))))))

-- D&D 3.5 SRD / Pathfinder Kingmaker attack distribution under Fortune & 2-round Bellman Duel Win DP
pf1eAttackDist : Int -> Fuel -> Fuel -> Int -> Int -> Int -> Int -> Int -> AttackSpec
pf1eAttackDist sSides mAtk mConf tHit tCrit tConf dHit dCrit =
  split5 sSides (\ s0 s1 s2 s3 s4 ->
    withAffPair (dupFuel mAtk) (\ ma0 ma1 ->
      withAffPair (dupFuel ma1) (\ ma2 ma3 ->
        withAffPair (dupFuel mConf) (\ mc0 mc1 ->
          let cMiss = clampAff 1 (s0 - 1) (tHit - 1)
              cTh0  = clampAff 1 (s1 - 1) (tCrit - 1)
          in split3 cMiss (\ cm0 cm1 cm2 ->
               split2 cTh0 (\ ct0 ct1 ->
                 let cThreat = if cm0 < ct0 then ct1 else cm1
                     cConf   = clampAff 1 (s2 - 1) (tConf - 1)
                     smAtk   = powFuel s3 ma0
                     smConf  = powFuel s4 mc0
                     missN   = powFuel cm2 ma2
                     noThN   = powFuel cThreat ma3
                     cfFailN = powFuel cConf mc1
                 in split2 smAtk (\ sma0 sma1 ->
                      split4 smConf (\ smc0 smc1 smc2 smc3 ->
                        split2 missN (\ mn0 mn1 ->
                          split2 noThN (\ nt0 nt1 ->
                            split2 cfFailN (\ cf0 cf1 ->
                              let normHit = nt0 - mn0
                                  threatN = sma0 - nt1
                              in split2 threatN (\ th0 th1 ->
                                   let pMiss = mn1 * smc0
                                       pHit  = normHit * smc1 + th0 * cf0
                                       pCrit = th1 * (smc2 - cf1)
                                       den   = sma1 * smc3
                                   in MkAttackSpec pMiss pHit pCrit den dHit dCrit))))))))))))

duelWin1NumCore : Bool -> Bool -> Int -> Int -> Int -> Int -> Int -> Int -> Int
duelWin1NumCore False _     _  _  _  den _  _  = den
duelWin1NumCore True  False _  _  _  _   _  _  = 0
duelWin1NumCore True  True  hb ph pc _   dh dc =
  split2 hb (\ hb0 hb1 ->
    pickInt (not (dh < hb0)) ph + pickInt (not (dc < hb1)) pc)

duelWin1Num : Int -> Int -> AttackSpec -> Int
duelWin1Num ha hb atk =
  withAttackSpec atk (\ _ ph pc den dh dc ->
    split2 hb (\ hb0 hb1 ->
      duelWin1NumCore (0 < hb0) (0 < ha) hb1 ph pc den dh dc))

duelOpp2NumCore : Bool -> Int -> Int -> AttackSpec -> AttackSpec -> Int
duelOpp2NumCore False _   _   atkA atkB =
  withAttackSpec atkA (\ _ _ _ dA _ _ ->
    withAttackSpec atkB (\ _ _ _ dB _ _ -> dB * dA))
duelOpp2NumCore True  hpA nhB atkA atkB =
  split3 hpA (\ ha0 ha1 ha2 ->
    split3 nhB (\ hb0 hb1 hb2 ->
      withAffPair (dupAttackSpec atkA) (\ a0 a12 ->
        withAffPair (dupAttackSpec a12) (\ a1 a2 ->
          withAttackSpec atkB (\ pmB phB pcB _ dhB dcB ->
            pmB * duelWin1Num ha0 hb0 a0
            + phB * duelWin1Num (ha1 - dhB) hb1 a1
            + pcB * duelWin1Num (ha2 - dcB) hb2 a2)))))

duelOpp2Num : Int -> Int -> AttackSpec -> AttackSpec -> Int
duelOpp2Num hpA nhB atkA atkB =
  split2 nhB (\ hb0 hb1 ->
    duelOpp2NumCore (0 < hb0) hpA hb1 atkA atkB)

duel2RoundWinGo : Bool -> Bool -> Int -> Int -> AttackSpec -> AttackSpec -> AffPair Int Int
duel2RoundWinGo False _     _   _   _    _    = MkAffPair 1 1
duel2RoundWinGo True  False _   _   _    _    = MkAffPair 0 1
duel2RoundWinGo True  True  hpA hpB atkA atkB =
  split3 hpA (\ ha0 ha1 ha2 ->
    split3 hpB (\ hb0 hb1 hb2 ->
      withAffPair (dupAttackSpec atkA) (\ aRoot aRest ->
        withAffPair (dupAttackSpec aRest) (\ a0 a12 ->
          withAffPair (dupAttackSpec a12) (\ a1 a2 ->
            withAffPair (dupAttackSpec atkB) (\ bRoot bRest ->
              withAffPair (dupAttackSpec bRest) (\ b0 b12 ->
                withAffPair (dupAttackSpec b12) (\ b1 b2 ->
                  withAttackSpec aRoot (\ pmA phA pcA dA dhA dcA ->
                    withAttackSpec bRoot (\ _ _ _ dB _ _ ->
                      split2 dA (\ dA0 dA1 ->
                        let num = pmA * duelOpp2Num ha0 hb0 a0 b0
                                + phA * duelOpp2Num ha1 (hb1 - dhA) a1 b1
                                + pcA * duelOpp2Num ha2 (hb2 - dcA) a2 b2
                            den = dA0 * dB * dA1
                        in MkAffPair num den))))))))))

duel2RoundWinPair : Int -> Int -> AttackSpec -> AttackSpec -> AffPair Int Int
duel2RoundWinPair hpA hpB atkA atkB =
  split2 hpA (\ ha0 ha1 ->
    split2 hpB (\ hb0 hb1 ->
      duel2RoundWinGo (0 < hb0) (0 < ha0) ha1 hb1 atkA atkB))

duelMoveBeatsPair : Int -> Int -> AttackSpec -> AttackSpec -> AttackSpec -> Bool
duelMoveBeatsPair hpA hpB atkA1 atkA2 atkB =
  withAffPair (dupAttackSpec atkB) (\ b1 b2 ->
    split2 hpA (\ ha0 ha1 ->
      split2 hpB (\ hb0 hb1 ->
        withAffPair (duel2RoundWinPair ha0 hb0 atkA1 b1) (\ n1 d1 ->
          withAffPair (duel2RoundWinPair ha1 hb1 atkA2 b2) (\ n2 d2 ->
            (n1 * d2) < (n2 * d1))))))

{-# COMPILE AGDA2HS intEqAff #-}
{-# COMPILE AGDA2HS clampAff #-}
{-# COMPILE AGDA2HS pickInt #-}
{-# COMPILE AGDA2HS fortune2dExactPair #-}
{-# COMPILE AGDA2HS fortune2dHalfRoundedBranchless #-}
{-# COMPILE AGDA2HS stirlingStepList #-}
{-# COMPILE AGDA2HS stirlingFromPrev #-}
{-# COMPILE AGDA2HS stirlingRow #-}
{-# COMPILE AGDA2HS stirlingTail #-}
{-# COMPILE AGDA2HS gapSumGo #-}
{-# COMPILE AGDA2HS fortuneGapExact #-}
{-# COMPILE AGDA2HS bertrandMinExact #-}
{-# COMPILE AGDA2HS pf2eRawDeg #-}
{-# COMPILE AGDA2HS pf2eCountLe #-}
{-# COMPILE AGDA2HS pf2eCountLeExact #-}
{-# COMPILE AGDA2HS pf2eFortune2Num #-}
{-# COMPILE AGDA2HS pf2eFortuneFuel #-}
{-# COMPILE AGDA2HS pf2eSingleNumScaled #-}
{-# COMPILE AGDA2HS pf2eFortuneBeatsBonus #-}
{-# COMPILE AGDA2HS pf1eAttackDist #-}
{-# COMPILE AGDA2HS duelWin1NumCore #-}
{-# COMPILE AGDA2HS duelWin1Num #-}
{-# COMPILE AGDA2HS duelOpp2NumCore #-}
{-# COMPILE AGDA2HS duelOpp2Num #-}
{-# COMPILE AGDA2HS duel2RoundWinGo #-}
{-# COMPILE AGDA2HS duel2RoundWinPair #-}
{-# COMPILE AGDA2HS duelMoveBeatsPair #-}

--------------------------------------------------------------------------------
-- PART V: SINGLE-PASS O(N) REFLECTION CHECKER & CONNECTED WITNESS ENTRYPOINT
--------------------------------------------------------------------------------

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

peelTel : List (Σ String (\ _ -> Arg ReflType)) -> List Nat -> (List Occur × (Bool × List Nat))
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
    ... | (_    , False) = typeError (strErr "Affine violation: @ω binder used >1 time or forbidden dupInt!" ∷ [])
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
nthBool4 b0 _  _  _  zero                    = b0
nthBool4 _  b1 _  _  (suc zero)              = b1
nthBool4 _  _  b2 _  (suc (suc zero))        = b2
nthBool4 _  _  _  b3 (suc (suc (suc zero)))  = b3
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
boundedMarkov4Bridge True  _     _     _     = boundedMarkovGoStep 0 True _
boundedMarkov4Bridge False True  _     _     =
  eqTrans (boundedMarkovGoStep 0 False _) (boundedMarkovGoStep 1 True _)
boundedMarkov4Bridge False False True  _     =
  eqTrans (boundedMarkovGoStep 0 False _)
    (eqTrans (boundedMarkovGoStep 1 False _) (boundedMarkovGoStep 2 True _))
boundedMarkov4Bridge False False False True  =
  eqTrans (boundedMarkovGoStep 0 False _)
    (eqTrans (boundedMarkovGoStep 1 False _)
      (eqTrans (boundedMarkovGoStep 2 False _) (boundedMarkovGoStep 3 True _)))
boundedMarkov4Bridge False False False False =
  eqTrans (boundedMarkovGoStep 0 False _)
    (eqTrans (boundedMarkovGoStep 1 False _)
      (eqTrans (boundedMarkovGoStep 2 False _) (boundedMarkovGoStep 3 False [])))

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
stepModelElBridge h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel _ _ mEl =
  modelToEl
    (stepModelWithPolicyCore h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel (elToModel mEl))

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
    @0 ctWitness     : ∀ (f : Int -> Int) -> DNeg (Exists Int (\ e -> ∀ x -> Exists Int (\ s -> qStep e x s ≡ halt (f x))))

stepModelWithPolicy :
  @0 ConnectedSemanticsWitness ->
  Hyper -> Bool ->
  Int -> Int -> Int -> Int ->
  Bool -> Bool -> Bool -> Bool ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model -> Model
stepModelWithPolicy _ h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel m =
  stepModelWithPolicyCore h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel m

{-# COMPILE AGDA2HS stepModelWithPolicy #-}

@0 stepModelRawWitness : Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))
stepModelRawWitness = checkAffineWitness stepModelRaw

@0 learnerSuiteAffProof : Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))
learnerSuiteAffProof = checkAffineSuite
  ( quote absAff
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
  ∷ quote dupAttackSpec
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
  ∷ quote intEqAff
  ∷ quote clampAff
  ∷ quote pickInt
  ∷ quote fortune2dExactPair
  ∷ quote fortune2dHalfRoundedBranchless
  ∷ quote stirlingStepList
  ∷ quote stirlingFromPrev
  ∷ quote stirlingRow
  ∷ quote stirlingTail
  ∷ quote gapSumGo
  ∷ quote fortuneGapExact
  ∷ quote bertrandMinExact
  ∷ quote pf2eRawDeg
  ∷ quote pf2eCountLe
  ∷ quote pf2eCountLeExact
  ∷ quote pf2eFortune2Num
  ∷ quote pf2eFortuneFuel
  ∷ quote pf2eSingleNumScaled
  ∷ quote pf2eFortuneBeatsBonus
  ∷ quote pf1eAttackDist
  ∷ quote duelWin1NumCore
  ∷ quote duelWin1Num
  ∷ quote duelOpp2NumCore
  ∷ quote duelOpp2Num
  ∷ quote duel2RoundWinGo
  ∷ quote duel2RoundWinPair
  ∷ quote duelMoveBeatsPair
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
    (stepModelElBridge champHyper False 0 0 0 0 False False False False 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1)
    canonCT

stepModelConnected :
  Hyper -> Bool ->
  Int -> Int -> Int -> Int ->
  Bool -> Bool -> Bool -> Bool ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model -> Model
stepModelConnected h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel m =
  stepModelWithPolicy learnerSuiteWitness h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel m

@0 stepModelConnectedAffProof : Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))
stepModelConnectedAffProof = checkAffineWitness stepModelConnected

{-# COMPILE AGDA2HS stepModelConnected #-}

@0 connectedRolloutDC :
  (h : Hyper) -> (l2Coupled : Bool) ->
  (q0 q1 q2 q3 : Int) ->
  (b0 b1 b2 b3 : Bool) ->
  (x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel : Int) ->
  (m0 : Model) ->
  Exists (Nat -> Model)
    (\ seqFn -> AffPair (seqFn zero ≡ m0)
      (∀ n -> seqFn (suc n) ≡ stepModelConnected h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel (seqFn n)))
connectedRolloutDC h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel m0 =
  stepTrajectoryDC (stepModelConnected h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel) m0

@0 connectedTailStability :
  (h : Hyper) -> (l2Coupled : Bool) ->
  (q0 q1 q2 q3 : Int) ->
  (b0 b1 b2 b3 : Bool) ->
  (x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel : Int) ->
  (Inv : Model -> Set) ->
  (m0 : Model) ->
  Inv m0 ->
  (∀ m -> Inv m -> Inv (stepModelConnected h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel m)) ->
  ∀ n -> Inv (Exists.val (connectedRolloutDC h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel m0) n)
connectedTailStability h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel Inv m0 inv0 pres =
  inductiveTailStability
    (stepModelConnected h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel)
    Inv m0 inv0 pres
    (connectedRolloutDC h l2Coupled q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel m0)
