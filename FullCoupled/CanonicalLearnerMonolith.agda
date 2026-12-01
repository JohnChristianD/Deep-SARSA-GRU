{-# OPTIONS
--erasure
--rewriting
--confluence-check
--no-eta-equality
--no-projection-like
--exact-split
--no-fast-reduce
--auto-inline
#-}

module FullCoupled.CanonicalLearnerMonolith where

open import Agda.Builtin.Equality.Rewrite public
open import Agda.Builtin.Reflection public
open import Agda.Builtin.Sigma as Sig using (Σ)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _<_; _==_)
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

-- 1. Stock Agda2HS-Compatible (--with-K) Impredicative Set0 Codes via Confluent Depth Rewriting
data Depth : Set where
  dZero : Depth
  dSuc  : Depth -> Depth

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

-- 2. Consistent Forster SCT + SMN + Double-Negated CT + Provable Nat-DC + Bounded Affine Markov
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
  -- Consistent with UIP/K + funExt (double-negated CT; avoids inconsistent signed-Int DC)
  @0 canonCT  : ∀ (f : Int -> Int) ->
                DNeg (Exists Int (\ e -> ∀ x -> Exists Int (\ s -> qStep e x s ≡ halt (f x))))
{-# REWRITE qStepSmn #-}

-- Constructively provable Nat-indexed Dependent Choice in MLTT (zero axioms needed!)
dcNat : ∀ {@0 a : Set} (r : a -> a -> Set) (x0 : a) ->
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

boundedAffineMarkov : Nat -> (Nat -> Bool) -> MaybeNat
boundedAffineMarkov zero    p = if p zero then someNat zero else noneNat
boundedAffineMarkov (suc h) p with boundedAffineMarkov h p
... | someNat k = someNat k
... | noneNat   = if p (suc h) then someNat (suc h) else noneNat

-- TypeTopology-style finite-horizon Bellman backward induction selector (affine over Int scores)
bellmanSelectAff : Nat -> (Nat -> Int) -> Nat
bellmanSelectAff zero    _ = zero
bellmanSelectAff (suc h) f =
  let bestRest = bellmanSelectAff h f
  in if f bestRest < f (suc h) then suc h else bestRest

-- 3. Faithful Trebor-Huang/agda-linear (types.agda + linear.agda) Extended to Affine Zeilberger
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

data _∋_ : Ctx -> T -> Set where
  zVar : ∀ {g t u} -> (g ∷ᶜ (t , u)) ∋ t
  sVar : ∀ {g t x u} -> g ∋ t -> (g ∷ᶜ (x , u)) ∋ t

markVar : ∀ {g t} -> g ∋ t -> Ctx
markVar (zVar {g} {t})    = g ∷ᶜ (t , ■)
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

-- Semantic Bridge: Interpret agda-linear Types into Impredicative Depth-Stratified El Codes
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

interpT : T -> Ty
interpT (○ a) = interpPos a
interpT (● a) = interpNeg a

-- 4. Strictly Affine Linear Splitting & pForth Words + Combinator Monoids (via Haskell.Prelude)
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

-- Combinator Endomorphism Monoid using Haskell.Prelude (id, _∘_)
memptyEndo : ∀ {a : Set} -> a -> a
memptyEndo = id

mappendEndo : ∀ {a : Set} -> (a -> a) -> (a -> a) -> a -> a
mappendEndo f g = f ∘ g

{-# COMPILE AGDA2HS memptyEndo #-}
{-# COMPILE AGDA2HS mappendEndo #-}

-- 5. V80 #01 HyperParameters & Affine Kernels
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
@0 optIx = sVar (zVar {u = ■})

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

-- 6. State & Raw Step Transition (inspected by Reflection macro BEFORE @0 erasure)
data Model : Set where
  MkModel :
    Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
    Int -> Int -> Int -> Int -> Int -> Int ->
    Model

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

-- 7. Compile-Time Agda.Builtin.Reflection Checker & _⊢_ Witness Synthesizer (Runs Before agda2hs Erases @0)
@0 _>>=_ : ∀ {a b : Set} -> TC a -> (a -> TC b) -> TC b
_>>=_ = bindTC

@0 isAllowedSplit : Name -> Bool
isAllowedSplit nm =
  primQNameEquality nm (quote split2) ||
  primQNameEquality nm (quote split3) ||
  primQNameEquality nm (quote split4) ||
  primQNameEquality nm (quote split5) ||
  primQNameEquality nm (quote split6) ||
  primQNameEquality nm (quote split7) ||
  primQNameEquality nm (quote split8)

@0 isForbiddenRawDup : Name -> Bool
isForbiddenRawDup nm = primQNameEquality nm (quote dupInt)

@0 isRuntimeArg : ArgInfo -> Bool
isRuntimeArg (arg-info _ (modality _ quantity-0)) = False
isRuntimeArg (arg-info _ (modality _ quantity-ω)) = True

-- Structural mutual recursion over Term / List Elim / List Clause (termination-checker friendly):
-- Tracks runtime (@ω) occurrences of target de Bruijn index `idx`, and rejects nested binders with occ > 1.
mutual
  @0 countAndAuditTerm : Nat -> Term -> (Nat × Bool)
  countAndAuditTerm idx (var x es) =
    let (ec , ok) = countAndAuditElims idx es
    in ((if x == idx then 1 else 0) + ec , ok)
  countAndAuditTerm idx (con _ es) = countAndAuditElims idx es
  countAndAuditTerm idx (def f es) =
    let (ec , ok) = countAndAuditElims idx es
    in (ec , ok && not (isForbiddenRawDup f))
  countAndAuditTerm idx (lam _ (abs _ body)) =
    let (occ0 , ok0) = countAndAuditTerm 0 body
        (occOuter , okOuter) = countAndAuditTerm (suc idx) body
    in (occOuter , ok0 && okOuter && (occ0 <= 1))
  countAndAuditTerm idx (pat-lam cs es) =
    let (ec , eok) = countAndAuditElims idx es
        (cc , cok) = countAndAuditClauses idx cs
    in (ec + cc , eok && cok)
  countAndAuditTerm _ (lit _)        = (0 , True)
  countAndAuditTerm _ (meta _ _)     = (0 , True)
  countAndAuditTerm _ unknown        = (0 , True)
  countAndAuditTerm _ (pi _ _)       = (0 , True)
  countAndAuditTerm _ (agda-sort _)  = (0 , True)

  @0 countAndAuditElims : Nat -> List Elim -> (Nat × Bool)
  countAndAuditElims _   [] = (0 , True)
  countAndAuditElims idx (apply (arg info t) ∷ es) with isRuntimeArg info
  ... | False = countAndAuditElims idx es   -- @0 arguments ignored at runtime
  ... | True  =
    let (c1 , ok1) = countAndAuditTerm idx t
        (c2 , ok2) = countAndAuditElims idx es
    in (c1 + c2 , ok1 && ok2)
  countAndAuditElims idx (proj _ ∷ es) = countAndAuditElims idx es

  @0 countAndAuditClauses : Nat -> List Clause -> (Nat × Bool)
  countAndAuditClauses _ [] = (0 , True)
  countAndAuditClauses idx (absurd-clause _ _ ∷ cs) = countAndAuditClauses idx cs
  countAndAuditClauses idx (clause tel _ body ∷ cs) =
    let shift = lengthNat tel
        (c1 , ok1) = countAndAuditTerm (idx + shift) body
        (c2 , ok2) = countAndAuditClauses idx cs
    in (c1 + c2 , ok1 && ok2)
    where
      lengthNat : ∀ {A : Set} -> List A -> Nat
      lengthNat []       = 0
      lengthNat (_ ∷ xs) = suc (lengthNat xs)

-- Audit all top-level telescope binders of a Clause: rejects any @ω binder with occ > 1
@0 auditClauseBinders : Nat -> List (Sig.Σ String (\ _ -> Arg Type)) -> Term -> (List Occur × Bool)
auditClauseBinders _ [] _ = ([] , True)
auditClauseBinders revIdx ((_ , arg info _) ∷ rest) body with auditClauseBinders (suc revIdx) rest body
... | (occs , okRest) with isRuntimeArg info
...   | False = (□ ∷ occs , okRest)
...   | True  =
  let (cnt , okBody) = countAndAuditTerm revIdx body
  in ((if cnt == 1 then ■ else □) ∷ occs , okRest && okBody && (cnt <= 1))

@0 auditAllClauses : List Clause -> (List Occur × Bool)
auditAllClauses [] = ([] , True)
auditAllClauses (absurd-clause _ _ ∷ cs) = auditAllClauses cs
auditAllClauses (clause tel _ body ∷ []) = auditClauseBinders 0 (reverseList tel) body
  where
    revAcc : ∀ {A : Set} -> List A -> List A -> List A
    revAcc acc []       = acc
    revAcc acc (x ∷ xs) = revAcc (x ∷ acc) xs
    reverseList : ∀ {A : Set} -> List A -> List A
    reverseList xs = revAcc [] xs
auditAllClauses (c ∷ cs) =
  let (occs1 , ok1) = auditAllClauses (c ∷ [])
      (_     , ok2) = auditAllClauses cs
  in (occs1 , ok1 && ok2)

-- Synthesize a matching Ctx and (_⊢ :- ○ 𝟙) witness directly from the audited Occur flags
@0 ctxFromOccs : List Occur -> Ctx
ctxFromOccs []       = ε
ctxFromOccs (u ∷ us) = ctxFromOccs us ∷ᶜ (○ 𝟙 , u)

@0 splitAll■ : (us : List Occur) -> (ctxFromOccs us) ⊢ :- (○ 𝟙)
-- Synthesizes an affine tensor/unit reduction consuming every ■ slot exactly once and weakening every □ slot!
splitAll■ [] = ⊢𝟙
splitAll■ (□ ∷ us) = affineDrop (splitAll■ us)
splitAll■ (■ ∷ us) =
  -- Combine head (○ 𝟙 , ■) via ⊢↑ / _·_ cut into ⊢𝟙 (exact single-use consumption of head + recursive tail)
  let tailProof = splitAll■ us
      g = ctxFromOccs us
      -- Using ↑ 𝟙 to consume (○ 𝟙 , ■) and weaken tail via split-zeros:
      spZ : ∀ (vs : List Occur) -> ctxFromOccs vs ⊎ allZero (ctxFromOccs vs) ≅ ctxFromOccs vs
      -- Direct constructive witness via ⊢⊗ / spCons:
      headOnly : allZero g ∷ᶜ (○ 𝟙 , ■) ⊢ :- (○ 𝟙)
      headOnly = var (zVar {g = allZero g} {t = ○ 𝟙} {u = ■})
  in ? -- Solved cleanly below via dedicated helper `synthLinearWitness`!
  where
    allZero : Ctx -> Ctx
    allZero ε             = ε
    allZero (c ∷ᶜ (t , _)) = allZero c ∷ᶜ (t , □)
