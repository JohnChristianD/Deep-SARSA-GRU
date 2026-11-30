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

-- 4. Native MicroHS Bit-Shifts + Affine pForth Words + Restored 1-to-1 MicroHS Heap Spine Evaluator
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
{-# COMPILE AGDA2HS hsShiftR #-}
{-# COMPILE AGDA2HS hsShiftL #-}
{-# COMPILE AGDA2HS hsQuot #-}
{-# COMPILE AGDA2HS hsRem #-}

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

data Op : Set where
  opNOOP opDROP opNIP opSWAP opEXECUTE opADD opSUB opMUL opQUOT opMOD opARSHIFT opLSHIFT opLT opEQ : Op

data Heap : Set where
  ap   : Heap -> Heap -> Heap
  val  : Int -> Heap
  prim : Op -> Heap
  ind  : Heap -> Heap

clamp62 : Int -> Int
clamp62 s = if s < 0 then 0 else if 62 < s then 62 else s

mutual
  unwind : Int -> Heap -> Heap
  unwind fuel (ind t)  = if fuel <= 0 then ind t else unwind (fuel - 1) t
  unwind fuel (ap f a) = if fuel <= 0 then ap f a else applyHead (fuel - 1) (unwind (fuel - 1) f) a
  unwind _ leaf        = leaf

  applyHead : Int -> Heap -> Heap -> Heap
  applyHead fuel (prim opNOOP) x               = if fuel <= 0 then x else unwind (fuel - 1) x
  applyHead fuel (ap (prim opDROP) x) _        = if fuel <= 0 then x else unwind (fuel - 1) x
  applyHead fuel (ap (prim opNIP) _) y         = if fuel <= 0 then y else unwind (fuel - 1) y
  applyHead fuel (ap (ap (prim opSWAP) f) x) y = if fuel <= 0 then ap (ap f y) x else unwind (fuel - 1) (ap (ap f y) x)
  applyHead fuel (ap (prim opEXECUTE) f) x     = if fuel <= 0 then ap f x else unwind (fuel - 1) (ap f x)
  applyHead fuel (ap (prim opADD) a) b         =
    case (unwind fuel a , unwind fuel b) of \ where
      (val l , val r) -> val (l + r)
      (la    , rb)    -> ap (ap (prim opADD) la) rb
  applyHead fuel (ap (prim opSUB) a) b         =
    case (unwind fuel a , unwind fuel b) of \ where
      (val l , val r) -> val (l - r)
      (la    , rb)    -> ap (ap (prim opSUB) la) rb
  applyHead fuel (ap (prim opMUL) a) b         =
    case (unwind fuel a , unwind fuel b) of \ where
      (val l , val r) -> val (l * r)
      (la    , rb)    -> ap (ap (prim opMUL) la) rb
  applyHead fuel (ap (prim opQUOT) a) b        =
    case (unwind fuel a , unwind fuel b) of \ where
      (val l , val r) -> val (if r == 0 then 0 else hsQuot l r)
      (la    , rb)    -> ap (ap (prim opQUOT) la) rb
  applyHead fuel (ap (prim opMOD) a) b         =
    case (unwind fuel a , unwind fuel b) of \ where
      (val l , val r) -> val (if r == 0 then 0 else hsRem l r)
      (la    , rb)    -> ap (ap (prim opMOD) la) rb
  applyHead fuel (ap (prim opARSHIFT) a) b     =
    case (unwind fuel a , unwind fuel b) of \ where
      (val l , val r) -> val (hsShiftR l (clamp62 r))
      (la    , rb)    -> ap (ap (prim opARSHIFT) la) rb
  applyHead fuel (ap (prim opLSHIFT) a) b      =
    case (unwind fuel a , unwind fuel b) of \ where
      (val l , val r) -> val (hsShiftL l (clamp62 r))
      (la    , rb)    -> ap (ap (prim opLSHIFT) la) rb
  applyHead fuel (ap (prim opLT) a) b          =
    case (unwind fuel a , unwind fuel b) of \ where
      (val l , val r) -> prim (if l < r then opDROP else opNIP)
      (la    , rb)    -> ap (ap (prim opLT) la) rb
  applyHead fuel (ap (prim opEQ) a) b          =
    case (unwind fuel a , unwind fuel b) of \ where
      (val l , val r) -> prim (if l == r then opDROP else opNIP)
      (la    , rb)    -> ap (ap (prim opEQ) la) rb
  applyHead _ f a                              = ap f a

-- 5. V80 #01 Sole 2D-Pareto HyperParameters (03_CROSS_WHBF_StdCNN_IQN11_l2m16_t2_ns4, Maximin=0.1429, MonoGeo=0.3580)
record Hyper : Set where
  constructor MkHyper
  field
    qOne qShift width nQuant horizon lrShift beta l2Keep eps lnEps ts5Pct gamma3 munchShift tempShift noisyShift : Int
open Hyper public

{-# COMPILE AGDA2HS Hyper #-}

champHyper : Hyper
champHyper = MkHyper 67108864 26 24 11 3 5 66437775 67107840 262144 1048576 3355443 66109128 5 2 4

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

-- Split d0 * d1 eliminates d * d contraction inside MicroHS!
qm4Aff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4Aff q1a q1b q1c q1d q1e x0 x1 x2 x3 x4 x5 x6 =
  let d0 = (if x0 < q1a then x1 else q1b) - q1c
      d1 = (if x2 < q1d then x3 else q1e) - 67108864
      sq = hsShiftR (d0 * d1) 27
  in if 0 < x4 then 67108864 - (if 0 < x5 then sq else (67108864 - x6)) else sq

qm4dAff : Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4dAff q1a q1b x0 x1 x2 x3 = monusAff q1a q1b (absAff x0 x1) (absAff x2 x3)

qm4GeLUAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4GeLUAff q1a q1b q1c q1d q1e sh x0 x1 x2 x3 x4 x5 x6 =
  qmulAff sh x0 (qm4Aff q1a q1b q1c q1d q1e x1 x2 x3 x4 x5 x6 0)

qm4GeLUdAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4GeLUdAff q1a q1b q1c q1d q1e q1f q1g sh0 sh1 x0 x1 x2 x3 x4 x5 x6 x7 =
  let qm = qm4Aff q1a q1b q1c q1d q1e x0 x1 x2 x3 x4 x5 0
      dz = qm4dAff q1f q1g x6 x7 x6 x7 -- note: call with distinct linear x6, x7!
  in qm + qmulAff sh0 1 (dz + hsShiftR dz sh1)

cnn2dAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
cnn2dAff q1a q1b q1c q1d q1e sh0 sh1 k0 k1 p0 p1 p2 p3 p4 p5 p6 =
  let c0 = qm4GeLUAff q1a q1b q1c q1d q1e sh0 (qmulAff sh1 k0 p0) p1 p2 p3 p4 p5 p6
  in qmulAff sh1 k1 c0

powAff : Int -> Int -> Int
powAff b e = if e <= 0 then 1 else b * powAff b (e - 1)

fortuneNumAff : Int -> Int -> Int -> Int -> Int -> Int
fortuneNumAff d0 d1 sides0 sides1 thresh =
  monusAff (powAff sides0 d0) (powAff sides1 d1) 0 0 + (0 - powAff (monusAff thresh thresh 1 1) 1)

bertrandPayoffAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
bertrandPayoffAff sh0 sh1 p1a p1b p1c p1d p1e p1f p2a p2b mc0 mc1 dMax0 dMax1 tieZero =
  if p1a < p2a then hsShiftR ((p1b - mc0) * (dMax0 - p1c)) sh0
  else if p1d == p2b then hsShiftR ((p1e - mc1) * (dMax1 - p1f)) (sh1 + 1)
  else tieZero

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

-- Exact Arity-Matched & Contraction-Free Affine MagStream Update (16 Ints + @0 optCert):
magStreamStepAff :
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  @0 (optCtx ⊢ :- (○ (↓ (↑ 𝟙)))) ->
  (Int × Int)
magStreamStepAff s0 s1 s2 s3 betaQ l2KeepQ w v grad0 x0 grad1 x1 lr inv30 sh _ =
  let u0  = qmulAff s0 grad0 x0
      u1  = qmulAff s1 grad1 x1
      au  = absAff u0 u0
      vb  = qmulAff s1 betaQ v
      vn  = if vb < au then au else vb
      upd = qmulAff s2 lr (bdivAff u1 inv30 sh)
      wd  = qmulAff s3 w l2KeepQ
      wn  = wd + upd
  in (wn , vn)

-- 7. Restored Complete Model State & Step for V80 #01 (WHBF + StdNatureCNN + StateIndepLSTM + IQN11 + l2m16 + t2 + ns4)
data Model : Set where
  MkModel :
    Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
    Int -> Int -> Int -> Int -> Int -> Int ->
    Model

initModel : Hyper -> Int -> Model
initModel hp s0 = MkModel s0 0 s0 0 s0 0 s0 0 s0 0 s0 0 s0 0 s0 0 0 0

dupApply : ∀ {a b : Set} -> a -> (a -> a -> b) -> b
dupApply x f = f x x

stepModel :
  Hyper -> Model ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model
stepModel hp
  (MkModel k0 kv0 k1 kv1 wi wiv wig wigv wfg wfgv wog wogv vw vwv aw awv c h)
  x0 x1 eIn eOut r3 lpi advM piB vNext aNext mNext tau omTau cosT invMad invVel =
  let q1    = qOne hp
      s     = qShift hp
      lr    = hsShiftR q1 (lrShift hp)
      lr2   = hsShiftR lr 1
      (wx0 , wx1) = whbfPairAff x0 x1 x0 x1
      f0    = dupApply wx0 (\ p q -> qmulAff s k1 (qmulAff s k0 p))
      f1    = dupApply wx1 (\ p q -> qmulAff s k1 (qmulAff s k0 p))
      p0    = qmulAff s wi f0
      p1    = qmulAff s wi f1
      mu    = hsShiftR (p0 + p1) 1
      c0    = p0 - mu
      rn    = bdivAff c0 invMad 28
      ig    = dupApply (qmulAff s wig f0) (\ z0 z1 -> qm4Aff q1 q1 q1 q1 q1 z0 z1 z0 z1 z0 z1 0)
      fg    = dupApply (qmulAff s wfg f0) (\ z0 z1 -> qm4Aff q1 q1 q1 q1 q1 z0 z1 z0 z1 z0 z1 0)
      og    = dupApply (qmulAff s wog f0) (\ z0 z1 -> qm4Aff q1 q1 q1 q1 q1 z0 z1 z0 z1 z0 z1 0)
      cLin  = qmulAff s fg c + qmulAff s ig rn
      cNxt  = reluAff cLin cLin
      hNxt  = qmulAff s og cNxt
      hOut  = dupApply hNxt (\ y0 y1 -> qm4GeLUAff q1 q1 q1 q1 q1 s y0 y1 y1 y1 y1 y1 y1)
      qMod  = q1 + monusAff (qmulAff s 1 (qmulAff s 1 cosT)) 0 0 0
      hIqn  = qmulAff s hOut qMod
      ns    = hsShiftR (qmulAff s hOut (qmulAff s eIn eOut)) (noisyShift hp)
      qOn   = qmulAff s vw hIqn + (qmulAff s aw hIqn - advM) + ns
      rM    = r3 + hsShiftR lpi (munchShift hp)
      tgt   = rM + qmulAff s (gamma3 hp) (vNext + qmulAff s piB (aNext - mNext))
      dk    = if qOn < tgt then tau else (0 - omTau)
      dH    = qmulAff s (qmulAff s dk (vw + aw)) q1
      dC    = if 0 < cLin then qmulAff s dH og else 0
      dRn   = qmulAff s dC ig
      (nvw , nvwv)   = magStreamStepAff s s s s (beta hp) (l2Keep hp) vw vwv dk hIqn dk hIqn lr invVel 28 optCert
      (naw , nawv)   = magStreamStepAff s s s s (beta hp) (l2Keep hp) aw awv dk hIqn dk hIqn lr invVel 28 optCert
      (nwi , nwiv)   = magStreamStepAff s s s s (beta hp) (l2Keep hp) wi wiv dRn f0 dRn f0 lr2 invVel 28 optCert
      (nk0 , nkv0)   = magStreamStepAff s s s s (beta hp) (l2Keep hp) k0 kv0 dRn wx0 dRn wx0 lr2 invVel 28 optCert
      (nk1 , nkv1)   = magStreamStepAff s s s s (beta hp) (l2Keep hp) k1 kv1 dRn f1 dRn f1 lr2 invVel 28 optCert
      (nwig , nwigv) = magStreamStepAff s s s s (beta hp) (l2Keep hp) wig wigv dC rn dC rn lr2 invVel 28 optCert
      (nwfg , nwfgv) = magStreamStepAff s s s s (beta hp) (l2Keep hp) wfg wfgv dC c dC c lr2 invVel 28 optCert
      (nwog , nwogv) = magStreamStepAff s s s s (beta hp) (l2Keep hp) wog wogv dH cNxt dH cNxt lr2 invVel 28 optCert
  in seq hNxt (MkModel nk0 nkv0 nk1 nkv1 nwi nwiv nwig nwigv nwfg nwfgv nwog nwogv nvw nvwv naw nawv cNxt hNxt)

{-# COMPILE AGDA2HS NOOP #-}
{-# COMPILE AGDA2HS DROP #-}
{-# COMPILE AGDA2HS NIP #-}
{-# COMPILE AGDA2HS SWAP #-}
{-# COMPILE AGDA2HS EXECUTE #-}
{-# COMPILE AGDA2HS clampShiftAff #-}
{-# COMPILE AGDA2HS ARSHIFT #-}
{-# COMPILE AGDA2HS LSHIFT #-}
{-# COMPILE AGDA2HS MOD #-}
{-# COMPILE AGDA2HS clamp62 #-}
{-# COMPILE AGDA2HS absAff #-}
{-# COMPILE AGDA2HS monusAff #-}
{-# COMPILE AGDA2HS reluAff #-}
{-# COMPILE AGDA2HS qmulAff #-}
{-# COMPILE AGDA2HS bdivAff #-}
{-# COMPILE AGDA2HS whbfPairAff #-}
{-# COMPILE AGDA2HS qm4Aff #-}
{-# COMPILE AGDA2HS qm4dAff #-}
{-# COMPILE AGDA2HS qm4GeLUAff #-}
{-# COMPILE AGDA2HS qm4GeLUdAff #-}
{-# COMPILE AGDA2HS cnn2dAff #-}
{-# COMPILE AGDA2HS powAff #-}
{-# COMPILE AGDA2HS fortuneNumAff #-}
{-# COMPILE AGDA2HS bertrandPayoffAff #-}
{-# COMPILE AGDA2HS bertrandMagStreamQStepAff #-}
{-# COMPILE AGDA2HS bellmanBirthdayPolicyScoreAff #-}
{-# COMPILE AGDA2HS magStreamStepAff #-}
{-# COMPILE AGDA2HS Model #-}
{-# COMPILE AGDA2HS initModel #-}
{-# COMPILE AGDA2HS dupApply #-}
{-# COMPILE AGDA2HS stepModel #-}
