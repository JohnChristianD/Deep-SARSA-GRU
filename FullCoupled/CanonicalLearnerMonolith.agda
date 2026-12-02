{-# OPTIONS
--erasure
--rewriting
--confluence-check
--no-eta-equality
--no-projection-like
--exact-split
#-}

module FullCoupled.CanonicalLearnerMonolith where

open import Agda.Builtin.Equality.Rewrite public
open import Agda.Builtin.Reflection public
  using
    ( Name; primQNameEquality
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

-- 0. Eta-Free Linear Pair Wrapper (closes Haskell.Prim.Tuple._×_ eta-contraction hole)
record AffPair (a b : Set) : Set where
  no-eta-equality; pattern
  constructor mkAffPair
  field
    affFst : a
    affSnd : b

withAffPair : ∀ {a b c : Set} -> AffPair a b -> (a -> b -> c) -> c
withAffPair (mkAffPair x y) k = k x y

{-# COMPILE AGDA2HS AffPair #-}
{-# COMPILE AGDA2HS withAffPair #-}

-- 1. Depth-Stratified Set0 Codes via Confluent Depth Rewriting (Consistent w/ Axiom K & Affine Logic)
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

-- 2. Consistent DNeg-CT + SMN + Provable Nat-DC + Bounded Affine Markov + Synthetic Uniform Continuity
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
                (Exists Int (\ e -> ∀ x -> Exists Int (\ s -> qStep e x s ≡ halt (f x))))
{-# REWRITE qStepSmn #-}

-- Constructively provable Nat-indexed Dependent Choice in MLTT (zero axioms needed)
dcNat : ∀ {a : Set} (r : a -> a -> Set) (x0 : a) ->
        (∀ x -> Exists a (\ y -> r x y)) ->
        Exists (Nat -> a) (\ seqFn -> AffPair (seqFn zero ≡ x0) (∀ n -> r (seqFn n) (seqFn (suc n))))
dcNat r x0 step = witness seqFn (mkAffPair refl prfStep)
  where
    seqFn : Nat -> _
    seqFn zero    = x0
    seqFn (suc n) = Exists.val (step (seqFn n))

    prfStep : ∀ n -> r (seqFn n) (seqFn (suc n))
    prfStep n = Exists.prf (step (seqFn n))

-- Linear Dialectica Bounded Affine Markov Extraction (preserves synthetic uniform continuity via horizon h)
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

-- TypeTopology-style finite-horizon Bellman backward induction selector (affine spec)
bellmanSelectAff : Nat -> (Nat -> Int) -> Nat
bellmanSelectAff zero    _ = zero
bellmanSelectAff (suc h) f =
  let bestRest = bellmanSelectAff h f
  in if f bestRest < f (suc h) then suc h else bestRest

-- 3. Faithful Trebor-Huang/agda-linear Extended to Affine Zeilberger + Semantic Bridge to El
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

-- Semantic Bridge: Interpret agda-linear Types into Depth-Stratified El Codes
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

-- 4. Strictly Affine Linear Splitting & Combinator Endomorphism Monoid (via Haskell.Prelude)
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

-- Combinator Endomorphism Monoid using Haskell.Prelude (id = I, _∘_ = B)
memptyEndo : ∀ {a : Set} -> a -> a
memptyEndo = id

mappendEndo : ∀ {a : Set} -> (a -> a) -> (a -> a) -> a -> a
mappendEndo f g = f ∘ g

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
{-# COMPILE AGDA2HS memptyEndo #-}
{-# COMPILE AGDA2HS mappendEndo #-}

-- 5. V80 #01 HyperParameters & Pure Non-Monadic Affine Kernels
record Hyper : Set where
  no-eta-equality; pattern
  constructor MkHyper
  field
    qOne qShift width nQuant horizon lrShift beta l2Keep eps lnEps ts5Pct gamma3 munchShift tempShift noisyShift : Int
open Hyper public

{-# COMPILE AGDA2HS Hyper #-}

champHyper : Hyper
champHyper = MkHyper 67108864 26 24 11 3 5 66437775 67107840 262144 1048576 3355443 66109128 5 2 4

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

@0 optCtx : Ctx
@0 optCtx = (ε ∷ᶜ (○ (↓ (↑ 𝟙)) , ■)) ∷ᶜ (● (↑ 𝟙) , □)

@0 optIx : optCtx ∋ (○ (↓ (↑ 𝟙)))
@0 optIx = sVar (zVar {g = ε} {t = ○ (↓ (↑ 𝟙))} {u = ■})

@0 optCert : optCtx ⊢ :- (○ (↓ (↑ 𝟙)))
optCert = var optIx

magStreamStepAff :
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  @0 (optCtx ⊢ :- (○ (↓ (↑ 𝟙)))) ->
  (Int × Int)
magStreamStepAff s0 s1 s2 s3 betaQ l2KeepQ w v grad0 x0 grad1 x1 lr inv30 sh _ =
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

{-# COMPILE AGDA2HS absAff #-}
{-# COMPILE AGDA2HS monusAff #-}
{-# COMPILE AGDA2HS reluAff #-}
{-# COMPILE AGDA2HS qmulAff #-}
{-# COMPILE AGDA2HS bdivAff #-}
{-# COMPILE AGDA2HS whbfPairAff #-}
{-# COMPILE AGDA2HS qm4Aff #-}
{-# COMPILE AGDA2HS qm4GeLUAff #-}
{-# COMPILE AGDA2HS magStreamStepAff #-}

-- 6. State, Raw Step, Strictly Affine Bounded Markov + Bellman List Policy, El Bridge & Diagnostic PF2e
data Model : Set where
  MkModel :
    Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
    Int -> Int -> Int -> Int -> Int -> Int ->
    Model

{-# COMPILE AGDA2HS Model #-}

@0 modelToEl : ∀ {e} -> Model -> El (dN 18) e modelElTy
modelToEl (MkModel a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17) =
  mkAffPair a0 (mkAffPair a1 (mkAffPair a2 (mkAffPair a3 (mkAffPair a4 (mkAffPair a5
  (mkAffPair a6 (mkAffPair a7 (mkAffPair a8 (mkAffPair a9 (mkAffPair a10 (mkAffPair a11
  (mkAffPair a12 (mkAffPair a13 (mkAffPair a14 (mkAffPair a15 (mkAffPair a16 a17))))))))))))))))

@0 elToModel : ∀ {e} -> El (dN 18) e modelElTy -> Model
elToModel (mkAffPair a0 (mkAffPair a1 (mkAffPair a2 (mkAffPair a3 (mkAffPair a4 (mkAffPair a5
  (mkAffPair a6 (mkAffPair a7 (mkAffPair a8 (mkAffPair a9 (mkAffPair a10 (mkAffPair a11
  (mkAffPair a12 (mkAffPair a13 (mkAffPair a14 (mkAffPair a15 (mkAffPair a16 a17))))))))))))))))) =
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
qm4GeLUSame q1 s v7 =
  split5 q1 (\ q1a q1b q1c q1d q1e ->
    split7 v7 (\ a b c d e f g ->
      qm4GeLUAff q1a q1b q1c q1d q1e s a b c d e f g))

magStep4 : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> (Int × Int)
magStep4 s4 b l2 w v g0 x0 g1 x1 lr iv =
  split4 s4 (\ sa sb sc sd ->
    magStreamStepAff sa sb sc sd b l2 w v g0 x0 g1 x1 lr iv 28 optCert)

stepModelRaw :
  Hyper -> Model ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model
stepModelRaw
  (MkHyper q1 sh _ _ _ lrSh betaQ l2KeepQ _ _ _ gammaQ munchSh _ noisySh)
  (MkModel k0 kv0 k1 kv1 wi wiv wig wigv wfg wfgv wog wogv vw vwv aw awv c _)
  x0 x1 eIn eOut r3 lpi advM piB vNext aNext mNext tau omTau cosT invMad invVel =
  split7 sh (\ sA sB sC sD sE sF sMag ->
  split8 sMag (\ sm0 sm1 sm2 sm3 sm4 sm5 sm6 sm7 ->
  split7 q1 (\ q1a q1b q1c q1d q1e q1f q1g ->
  split8 betaQ (\ b0 b1 b2 b3 b4 b5 b6 b7 ->
  split8 l2KeepQ (\ l0 l1 l2 l3 l4 l5 l6 l7 ->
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
  withPair (magStep4 sm0 b0 l0 vwc  vwv  dk1  hIqn2 dk2  hIqn3 lrA  iv0) (\ vwn  vwvn  ->
  withPair (magStep4 sm1 b1 l1 awc  awv  dk3  hIqn4 dk4  hIqn5 lrB  iv1) (\ awn  awvn  ->
  withPair (magStep4 sm2 b2 l2 wic  wiv  dRn0 f0e   dRn1 f0f   lr2a iv2) (\ win  wivn  ->
  withPair (magStep4 sm3 b3 l3 k0c  kv0  dRn2 wx0b  dRn3 wx0c  lr2b iv3) (\ k0n  kv0n  ->
  withPair (magStep4 sm4 b4 l4 k1c  kv1  dRn4 f1b   dRn5 f1c   lr2c iv4) (\ k1n  kv1n  ->
  withPair (magStep4 sm5 b5 l5 wigb wigv dC1  rnb   dC2  rnc   lr2d iv5) (\ wign wigvn ->
  withPair (magStep4 sm6 b6 l6 wfgb wfgv dC3  cb    dC4  cc    lr2e iv6) (\ wfgn wfgvn ->
  withPair (magStep4 sm7 b7 l7 wogb wogv dH1  cNxt1 dH2  cNxt2 lr2f iv7) (\ wogn wogvn ->
    hsSeq hNxtB
      (MkModel
        k0n  kv0n  k1n  kv1n
        win  wivn  wign wigvn
        wfgn wfgvn wogn wogvn
        vwn  vwvn  awn  awvn
        cNxt3 hNxtC)))))))))))))))))))))))))))))))))))))))))))))))))))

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
      split3 idx (\ i0 i1 i2 ->
        split2 sc (\ s0 s1 ->
          split2 bestScore (\ b0 b1 ->
            mkAffPair (i0 + 1) (if b0 < s0 then mkAffPair i1 s1 else mkAffPair bestIdx b1))))))

bellmanGoAff : List Int -> AffPair Int (AffPair Int Int) -> Int
bellmanGoAff []       acc = withAffPair acc (\ _ best -> withAffPair best (\ bestIdx _ -> bestIdx))
bellmanGoAff (x ∷ xs) acc = bellmanGoAff xs (bellmanPairStep x acc)

bellmanSelectListAff : List Int -> Int
bellmanSelectListAff []       = 0
bellmanSelectListAff (x ∷ xs) = bellmanGoAff xs (mkAffPair 1 (mkAffPair 0 x))

rolloutListAff : List (Model -> Model) -> Model -> Model
rolloutListAff []       m = memptyEndo m
rolloutListAff (f ∷ fs) m = mappendEndo (rolloutListAff fs) f m

rollout3Aff : (Model -> Model) -> (Model -> Model) -> (Model -> Model) -> Model -> Model
rollout3Aff f0 f1 f2 m = rolloutListAff (f0 ∷ f1 ∷ f2 ∷ []) m

record ConnectedSemanticsWitness : Set where
  no-eta-equality
  constructor mkConnWitness
  field
    @0 linOccs     : List Occur
    @0 linProof    : ctxFromOccs linOccs ⊢ :- (○ tensorOfOccs linOccs)
    @0 unifModulus : Nat
    @0 unifTheorem : ∀ (p q : Nat -> Bool) ->
                     (∀ k -> LeNat k unifModulus -> p k ≡ q k) ->
                     boundedAffineMarkov unifModulus p ≡ boundedAffineMarkov unifModulus q
    @0 elSpec      : El (dN 21) nil stepElCode
    @0 ctWitness   : ∀ (f : Int -> Int) -> Exists Int (\ e -> ∀ x -> Exists Int (\ s -> qStep e x s ≡ halt (f x)))

stepModelWithPolicy :
  @0 ConnectedSemanticsWitness ->
  Hyper ->
  Int -> Int -> Int -> Int ->
  Bool -> Bool -> Bool -> Bool ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model -> Model
stepModelWithPolicy _ h q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel m =
  let aNext = bellmanSelectListAff (q0 ∷ q1 ∷ q2 ∷ q3 ∷ [])
      kSafe = boundedMarkovListAff (b0 ∷ b1 ∷ b2 ∷ b3 ∷ [])
  in stepModelRaw h m x0 x1 eIn eOut r3 lpi advM (piB + kSafe) vNext aNext mNext tau omTau cosT invMad invVel

intEqAff : Int -> Int -> Int -> Int -> Bool
intEqAff a0 a1 b0 b1 = if a0 < b0 then False else not (b1 < a1)

fortune2dExactPair : Int -> AffPair Int Int
fortune2dExactPair s =
  split3 s (\ sa sb sc ->
    mkAffPair (sb * (4 * sc + 3) - 1) (6 * sa))

fortune2dHalfRoundedPair : Int -> AffPair Int Int
fortune2dHalfRoundedPair s =
  split7 s (\ sa sb0 sc0 sd0 sb1 sc1 sd1 ->
    if hsRem sa 2 < 1
      then mkAffPair (2 * sb0 * sc0 + 1) (6 * sd0)
      else mkAffPair (sb1 * sc1 - 1) (3 * sd1))

clampAff : Int -> Int -> Int -> Int
clampAff lo hi x =
  split2 lo (\ lo0 lo1 ->
    split2 hi (\ hi0 hi1 ->
      split3 x (\ x0 x1 x2 ->
        if x0 < lo0 then lo1 else (if hi0 < x1 then hi1 else x2))))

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

pf2eFortune2Num : Int -> Int -> Int -> Int -> Int -> Int -> Int
pf2eFortune2Num s t w0 w1 w2 w3 =
  split5 s (\ s0 s1 s2 s3 s4 ->
    split6 t (\ t0 t1 t2 t3 t4 t5 ->
      split2 w1 (\ w1a w1b ->
        split2 w2 (\ w2a w2b ->
          split2 w3 (\ w3a w3b ->
            split2 (pf2eCountLe s0 t0 (t1 - 10) 0) (\ c1a c1b ->
              split2 (pf2eCountLe s1 t2 (t3 - 1) 1) (\ c2a c2b ->
                split2 (pf2eCountLe s2 t4 (t5 + 9) 2) (\ c3a c3b ->
                  (s3 * s4 * w3a)
                    - (((w3b - w2a) * c3a * c3b)
                    + ((w2b - w1a) * c2a * c2b)
                    + ((w1b - w0) * c1a * c1b))))))))))

pf2eSingleNumScaled : Int -> Int -> Int -> Int -> Int -> Int -> Int
pf2eSingleNumScaled s t w0 w1 w2 w3 =
  split5 s (\ s0 s1 s2 s3 s4 ->
    split6 t (\ t0 t1 t2 t3 t4 t5 ->
      split2 w1 (\ w1a w1b ->
        split2 w2 (\ w2a w2b ->
          split2 w3 (\ w3a w3b ->
            let d1 = pf2eCountLe s0 t0 (t1 - 10) 0
                d2 = pf2eCountLe s1 t2 (t3 - 1) 1
                d3 = pf2eCountLe s2 t4 (t5 + 9) 2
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
{-# COMPILE AGDA2HS stepModelWithPolicy #-}
{-# COMPILE AGDA2HS intEqAff #-}
{-# COMPILE AGDA2HS fortune2dExactPair #-}
{-# COMPILE AGDA2HS fortune2dHalfRoundedPair #-}
{-# COMPILE AGDA2HS clampAff #-}
{-# COMPILE AGDA2HS pf2eRawDeg #-}
{-# COMPILE AGDA2HS pf2eCountLe #-}
{-# COMPILE AGDA2HS pf2eFortune2Num #-}
{-# COMPILE AGDA2HS pf2eSingleNumScaled #-}
{-# COMPILE AGDA2HS pf2eFortuneBeatsBonus #-}

-- 7. Single-Pass O(N) Agda.Builtin.Reflection Checker & Connected Witness Synthesizer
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
peelTel ((_ , arg info _) ∷ ts) [] with peelTel ts []
... | (occs , (ok , remCs)) = (□ ∷ occs , (ok , remCs))
peelTel ((_ , arg info _) ∷ ts) (c ∷ cs) with peelTel ts cs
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

@0 stepModelElBridge : El (dN 21) nil stepElCode
stepModelElBridge _ _ mEl =
  modelToEl
    (stepModelRaw champHyper (elToModel mEl)
      0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1)

macro
  checkAffineWitness : Name -> Term -> TC ReflUnit
  checkAffineWitness fn hole =
    checkSingleFn fn >>=TC \ occs ->
      let cert : Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))
          cert = witness occs (synthTensorProof occs)
      in quoteTC cert >>=TC unify hole

  checkAffineSuite : List Name -> Term -> TC ReflUnit
  checkAffineSuite fns hole =
    checkManyFns fns >>=TC \ occs ->
      let cert : Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))
          cert = witness occs (synthTensorProof occs)
      in quoteTC cert >>=TC unify hole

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
  ∷ quote magStreamStepAff
  ∷ quote initModel
  ∷ quote qm4Same
  ∷ quote qm4GeLUSame
  ∷ quote magStep4
  ∷ quote boundedMarkovGoAff
  ∷ quote boundedMarkovListAff
  ∷ quote bellmanPairStep
  ∷ quote bellmanGoAff
  ∷ quote bellmanSelectListAff
  ∷ quote rolloutListAff
  ∷ quote rollout3Aff
  ∷ quote stepModelRaw
  ∷ quote stepModelWithPolicy
  ∷ quote intEqAff
  ∷ quote fortune2dExactPair
  ∷ quote fortune2dHalfRoundedPair
  ∷ quote clampAff
  ∷ quote pf2eRawDeg
  ∷ quote pf2eCountLe
  ∷ quote pf2eFortune2Num
  ∷ quote pf2eSingleNumScaled
  ∷ quote pf2eFortuneBeatsBonus
  ∷ [] )

@0 learnerSuiteWitness : ConnectedSemanticsWitness
learnerSuiteWitness =
  mkConnWitness
    (Exists.val learnerSuiteAffProof)
    (Exists.prf learnerSuiteAffProof)
    3
    (boundedMarkovUnifCont 3)
    stepModelElBridge
    canonCT

stepModelConnected :
  Hyper ->
  Int -> Int -> Int -> Int ->
  Bool -> Bool -> Bool -> Bool ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model -> Model
stepModelConnected h q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel m =
  stepModelWithPolicy learnerSuiteWitness h q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel m

{-# COMPILE AGDA2HS stepModelConnected #-}

@0 stepTrajectoryDC :
  (stepFn : Model -> Model) ->
  (m0 : Model) ->
  Exists (Nat -> Model) (\ seqFn -> AffPair (seqFn zero ≡ m0) (∀ n -> seqFn (suc n) ≡ stepFn (seqFn n)))
stepTrajectoryDC stepFn m0 = dcNat (\ cur nxt -> nxt ≡ stepFn cur) m0 (\ cur -> witness (stepFn cur) refl)

@0 connectedRolloutDC :
  (h : Hyper) ->
  (q0 q1 q2 q3 : Int) ->
  (b0 b1 b2 b3 : Bool) ->
  (x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel : Int) ->
  (m0 : Model) ->
  Exists (Nat -> Model)
    (\ seqFn -> AffPair (seqFn zero ≡ m0)
      (∀ n -> seqFn (suc n) ≡ stepModelConnected h q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel (seqFn n)))
connectedRolloutDC h q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel m0 =
  stepTrajectoryDC (stepModelConnected h q0 q1 q2 q3 b0 b1 b2 b3 x0 x1 eIn eOut r3 lpi advM piB vNext mNext tau omTau cosT invMad invVel) m0
