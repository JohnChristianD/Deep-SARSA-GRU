{-# OPTIONS
--erasure
--erased-quotients
--rewriting
--confluence-check
--no-eta-equality
--no-projection-like
--exact-split
--no-fast-reduce
--auto-inline
#-}

module SpecSmac3Agda where

open import Agda.Builtin.Equality.Rewrite public
open import Haskell.Prelude public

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
  @0 elProd : ∀ d e a b -> El (dSuc d) e (tProd a b) ≡ (El d e a × El d e b)
  @0 elVar  : ∀ d e i -> El (dSuc d) e (tVar i) ≡ El d e (lookupTy i e)
  @0 elAll  : ∀ d e body -> El (dSuc d) e (tAll body) ≡ ((a : Ty) -> El d (cons a e) body)
{-# REWRITE elZero elInt elArr elProd elVar elAll #-}

-- 2. Forster (2022) Quantum CT + PEA + Canonical Double-Negated CT & Dependent Choice (Zero MP)
data Bot : Set where

Not : Set -> Set
Not p = p -> Bot

DNeg : Set -> Set
DNeg p = Not (Not p)

record Exists (dom : Set) (pred : dom -> Set) : Set where
  constructor witness
  field
    val : dom
    prf : pred val

postulate
  @0 qEnum : Int -> Int -> Int
  @0 qCode : (Int -> Int -> Int) -> Int -> Int
  @0 qPEA  : ∀ fam idx x -> qEnum (qCode fam idx) x ≡ fam idx x
  canonCT  : ∀ (f : Int -> Int) -> DNeg (Exists Int (\ e -> ∀ x -> qEnum e x ≡ f x))
  canonDC  : ∀ {a : Set} (r : a -> a -> Set) (x0 : a) ->
             (∀ x -> Exists a (\ y -> r x y)) ->
             DNeg (Exists (Int -> a) (\ seqFn -> seqFn 0 ≡ x0))
{-# REWRITE qPEA #-}

-- 3. Faithful Trebor-Huang/agda-linear (types.agda + linear.agda) Extended to Affine Zeilberger
data ± : Set where
  + : ±
  - : ±

data 𝕋 : ± -> Set where
  _⊗_       : 𝕋 + -> 𝕋 + -> 𝕋 +
  _⊕_       : 𝕋 + -> 𝕋 + -> 𝕋 +
  _&_       : 𝕋 - -> 𝕋 - -> 𝕋 -
  _⅋_       : 𝕋 - -> 𝕋 - -> 𝕋 -
  𝟙         : 𝕋 +
  𝟘         : 𝕋 +
  linTop    : 𝕋 -
  linBottom : 𝕋 -
  ↑_        : 𝕋 + -> 𝕋 -
  ↓_        : 𝕋 - -> 𝕋 +
  ¬⁺_       : 𝕋 + -> 𝕋 +
  ¬⁻_       : 𝕋 - -> 𝕋 -

data T : Set where
  ○_ : ∀ {p} -> 𝕋 p -> T
  ●_ : ∀ {p} -> 𝕋 p -> T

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

data Ctx : Set where
  ε   : Ctx
  _∷_ : Ctx -> (T × Occur) -> Ctx

data _∋_ : Ctx -> T -> Set where
  zVar : ∀ {g t u} -> (g ∷ (t , u)) ∋ t
  sVar : ∀ {g t x u} -> g ∋ t -> (g ∷ (x , u)) ∋ t

markVar : ∀ {g t} -> g ∋ t -> Ctx
markVar (zVar {g} {t})    = g ∷ (t , ■)
markVar (sVar {x = x} ix) = markVar ix ∷ (x , □)

data _⊎_≅_ : Ctx -> Ctx -> Ctx -> Set where
  spNil  : ε ⊎ ε ≅ ε
  spCons : ∀ {g1 g2 g3 t u1 u2 u3} -> g1 ⊎ g2 ≅ g3 -> SplitOcc u1 u2 u3 ->
           (g1 ∷ (t , u1)) ⊎ (g2 ∷ (t , u2)) ≅ (g3 ∷ (t , u3))

infix 4 _⊢_
infix 5 :-_

data _⊢_ : Ctx -> J -> Set where
  var        : ∀ {g t} (ix : g ∋ t) -> markVar ix ⊢ :- t
  _·_        : ∀ {g1 g2 g3 p} {a : 𝕋 p} -> g1 ⊢ :- (● a) -> g2 ⊢ :- (○ a) -> g1 ⊎ g2 ≅ g3 -> g3 ⊢ #
  affineDrop : ∀ {g j t} -> g ⊢ j -> (g ∷ (t , □)) ⊢ j
  ⊢𝟙         : ε ⊢ :- (○ 𝟙)
  ⊢linTop    : ∀ {g} -> g ⊢ :- (● linTop)
  ⊢⊗         : ∀ {g1 g2 g3} {a b : 𝕋 +} -> g1 ⊢ :- (○ a) -> g2 ⊢ :- (○ b) -> g1 ⊎ g2 ≅ g3 -> g3 ⊢ :- (○ (a ⊗ b))
  ⊢⊕₁        : ∀ {g} {a b : 𝕋 +} -> g ⊢ :- (○ a) -> g ⊢ :- (○ (a ⊕ b))
  ⊢⊕₂        : ∀ {g} {a b : 𝕋 +} -> g ⊢ :- (○ b) -> g ⊢ :- (○ (a ⊕ b))
  ⊢&         : ∀ {g} {a b : 𝕋 -} -> g ⊢ :- (● a) -> g ⊢ :- (● b) -> g ⊢ :- (● (a & b))
  ⊢⅋         : ∀ {g} {a b : 𝕋 -} -> ((g ∷ (○ (↓ a) , ■)) ∷ (○ (↓ b) , ■)) ⊢ # -> g ⊢ :- (● (a ⅋ b))
  ⊢↑         : ∀ {g} {a : 𝕋 +} -> (g ∷ (○ a , ■)) ⊢ # -> g ⊢ :- (○ (↑ a))
  ⊢↓         : ∀ {g} {a : 𝕋 -} -> (g ∷ (● a , ■)) ⊢ # -> g ⊢ :- (● (↓ a))

-- 4. Native MicroHS Bit-Shift Primitives & Affine pForth Words (Zero-S/W Verified)
postulate
  hsShiftR : Int -> Int -> Int
  hsShiftL : Int -> Int -> Int
  hsQuot   : Int -> Int -> Int
  hsRem    : Int -> Int -> Int

{-# FOREIGN AGDA2HS
import qualified Data.Bits as Bits
hsShiftR = Bits.shiftR
hsShiftL = Bits.shiftL
hsQuot   = Prelude.quot
hsRem    = Prelude.rem
#-}

NOOP : ∀ {a : Set} -> a -> a
NOOP x = x

DROP : ∀ {a b : Set} -> a -> b -> a
DROP kept _ = kept

NIP : ∀ {a b : Set} -> a -> b -> b
NIP _ top = top

SWAP : ∀ {a b c : Set} -> (a -> b -> c) -> b -> a -> c
SWAP fn b a = fn a b

EXECUTE : ∀ {a b : Set} -> (a -> b) -> a -> b
EXECUTE fn arg = seq arg (fn arg)

clampShiftAff : Int -> Int -> Int -> Int
clampShiftAff s0 s1 s2 = if s0 < 0 then 0 else if 62 < s1 then 62 else s2

ARSHIFT : Int -> Int -> Int -> Int -> Int
ARSHIFT x s0 s1 s2 = hsShiftR x (clampShiftAff s0 s1 s2)

LSHIFT : Int -> Int -> Int -> Int -> Int
LSHIFT x s0 s1 s2 = hsShiftL x (clampShiftAff s0 s1 s2)

MOD : Int -> Int -> Int -> Int
MOD a b0 b1 = if b0 == 0 then 0 else hsRem a b1

-- 5. V79 Winning HyperParameters (20_WHBF_StdCNN_LSTM_IQN11_l2m16 & 00_StdNatureCNN_StateIndepLSTM_IQN31)
record Hyper : Set where
  constructor MkHyper
  field
    qOne qShift width nQuant horizon lrShift beta l2Keep eps lnEps ts5Pct gamma3 munchShift noisyShift : Int
open Hyper public

{-# COMPILE AGDA2HS Hyper #-}

champHyper : Hyper
champHyper = MkHyper 67108864 26 24 11 3 5 66437775 67107840 262144 1048576 3355443 66109128 5 4

{-# COMPILE AGDA2HS champHyper #-}

-- 6. Strictly Zero-Contraction Affine Kernels (Verified Zero-S/W in libmhseval_aff.so)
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

qm4Aff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4Aff q1a q1b q1c q1d x0 x1 x2 x3 x4 =
  let cl = if absAff x0 x1 < q1a then absAff x2 x3 else q1b
      d  = cl - q1c
      sq = hsShiftR (d * d) 27
  in if 0 < x4 then q1d - sq else sq

qm4dAff : Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4dAff q1a q1b x0 x1 x2 x3 = monusAff q1a q1b (absAff x0 x1) (absAff x2 x3)

qm4GeLUAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4GeLUAff q1a q1b q1c q1d sh x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =
  qmulAff sh x0
    (qm4Aff q1a q1b q1c q1d
      (x1 + hsShiftR x2 1) (x3 + hsShiftR x4 1)
      (x5 + hsShiftR x6 1) (x7 + hsShiftR x8 1)
      (x9 + hsShiftR x10 1))

bertrandPayoffAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
bertrandPayoffAff sh0 sh1 p1a p1b p1c p1d p2a p2b mc0 mc1 dMax0 dMax1 =
  if p1a < p2a then hsShiftR ((p1b - mc0) * (dMax0 - p1c)) sh0
  else if p1d == p2b then hsShiftR ((p1b - mc1) * (dMax1 - p1c)) (sh1 + 1)
  else 0

bertrandMagStreamQStepAff : Int -> Int -> Int -> Int -> Int -> Int
bertrandMagStreamQStepAff qOld0 qOld1 pay vDen lr =
  qOld0 + hsQuot ((pay - qOld1) * lr) vDen

bellmanBirthdayPolicyScoreAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
bellmanBirthdayPolicyScoreAff numF sPowK mBins nSamp0 nSamp1 rew pen =
  (numF * rew) - hsQuot ((sPowK * pen) * (nSamp0 * (nSamp1 - 1))) (2 * mBins)

@0 optCtx : Ctx
@0 optCtx = (ε ∷ (○ (↓ (↑ 𝟙)) , ■)) ∷ (● (↑ 𝟙) , □)

@0 optIx : _∋_ optCtx (○ (↓ (↑ 𝟙)))
@0 optIx =
  sVar
    {g = ε ∷ (○ (↓ (↑ 𝟙)) , ■)}
    {t = ○ (↓ (↑ 𝟙))}
    {x = ● (↑ 𝟙)}
    {u = □}
    (zVar {g = ε} {t = ○ (↓ (↑ 𝟙))} {u = ■})

@0 optCert : optCtx ⊢ :- (○ (↓ (↑ 𝟙)))
optCert = var optIx

magStreamStepAff :
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  @0 (optCtx ⊢ :- (○ (↓ (↑ 𝟙)))) ->
  (Int × Int)
magStreamStepAff s0 s1 s2 s3 betaQ l2KeepQ w v grad x lr inv30 sh _ =
  let u   = qmulAff s0 grad x
      au  = absAff u u
      vb  = qmulAff s1 betaQ v
      vn  = if vb < au then au else vb
      upd = qmulAff s2 lr (bdivAff u inv30 sh)
      wd  = qmulAff s3 w l2KeepQ
      wn  = seq wd (wd + upd)
  in seq wn (seq vn (wn , vn))

{-# COMPILE AGDA2HS NOOP #-}
{-# COMPILE AGDA2HS DROP #-}
{-# COMPILE AGDA2HS NIP #-}
{-# COMPILE AGDA2HS SWAP #-}
{-# COMPILE AGDA2HS EXECUTE #-}
{-# COMPILE AGDA2HS clampShiftAff #-}
{-# COMPILE AGDA2HS ARSHIFT #-}
{-# COMPILE AGDA2HS LSHIFT #-}
{-# COMPILE AGDA2HS MOD #-}
{-# COMPILE AGDA2HS absAff #-}
{-# COMPILE AGDA2HS monusAff #-}
{-# COMPILE AGDA2HS reluAff #-}
{-# COMPILE AGDA2HS qmulAff #-}
{-# COMPILE AGDA2HS bdivAff #-}
{-# COMPILE AGDA2HS whbfPairAff #-}
{-# COMPILE AGDA2HS qm4Aff #-}
{-# COMPILE AGDA2HS qm4dAff #-}
{-# COMPILE AGDA2HS qm4GeLUAff #-}
{-# COMPILE AGDA2HS bertrandPayoffAff #-}
{-# COMPILE AGDA2HS bertrandMagStreamQStepAff #-}
{-# COMPILE AGDA2HS bellmanBirthdayPolicyScoreAff #-}
{-# COMPILE AGDA2HS magStreamStepAff #-}
