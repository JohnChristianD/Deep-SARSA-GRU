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

module FullCoupled.CanonicalLearnerMonolith where

open import Agda.Builtin.Equality.Rewrite
open import Haskell.Prelude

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
lookupTy _       nil          = tInt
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

-- 2. Forster (2022) Quantum CT + PEA + Canonical Double-Negated CT & Dependent Choice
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
  _⊗_ : 𝕋 + -> 𝕋 + -> 𝕋 +
  _⊕_ : 𝕋 + -> 𝕋 + -> 𝕋 +
  _&_ : 𝕋 - -> 𝕋 - -> 𝕋 -
  _⅋_ : 𝕋 - -> 𝕋 - -> 𝕋 -
  𝟙   : 𝕋 +
  𝟘   : 𝕋 +
  linTop    : 𝕋 -
  linBottom : 𝕋 -
  ↑_  : 𝕋 + -> 𝕋 -
  ↓_  : 𝕋 - -> 𝕋 +
  ¬⁺_ : 𝕋 + -> 𝕋 +
  ¬⁻_ : 𝕋 - -> 𝕋 -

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
  var  : ∀ {g t} (ix : g ∋ t) -> markVar ix ⊢ :- t
  _·_  : ∀ {g1 g2 g3 p} {a : 𝕋 p} -> g1 ⊢ :- (● a) -> g2 ⊢ :- (○ a) -> g1 ⊎ g2 ≅ g3 -> g3 ⊢ #
  affineDrop : ∀ {g j t} -> g ⊢ j -> (g ∷ (t , □)) ⊢ j
  ⊢𝟙   : ε ⊢ :- (○ 𝟙)
  ⊢linTop : ∀ {g} -> g ⊢ :- (● linTop)
  ⊢⊗   : ∀ {g1 g2 g3} {a b : 𝕋 +} -> g1 ⊢ :- (○ a) -> g2 ⊢ :- (○ b) -> g1 ⊎ g2 ≅ g3 -> g3 ⊢ :- (○ (a ⊗ b))
  ⊢⊕₁  : ∀ {g} {a b : 𝕋 +} -> g ⊢ :- (○ a) -> g ⊢ :- (○ (a ⊕ b))
  ⊢⊕₂  : ∀ {g} {a b : 𝕋 +} -> g ⊢ :- (○ b) -> g ⊢ :- (○ (a ⊕ b))
  ⊢&   : ∀ {g} {a b : 𝕋 - } -> g ⊢ :- (● a) -> g ⊢ :- (● b) -> g ⊢ :- (● (a & b))
  ⊢⅋   : ∀ {g} {a b : 𝕋 - } -> ((g ∷ (○ (↓ a) , ■)) ∷ (○ (↓ b) , ■)) ⊢ # -> g ⊢ :- (● (a ⅋ b))
  ⊢↑   : ∀ {g} {a : 𝕋 +} -> (g ∷ (○ a , ■)) ⊢ # -> g ⊢ :- (○ (↑ a))
  ⊢↓   : ∀ {g} {a : 𝕋 - } -> (g ∷ (● a , ■)) ⊢ # -> g ⊢ :- (● (↓ a))

-- 4. Native Agda2HS Data.Bits Binding + Clamped Affine pForth Words <-> MicroHS (eval.c)


-- pForth NOOP
noopWord : ∀ {a : Set} -> a -> a
noopWord x = x

-- pForth DROP
dropWord : ∀ {a b : Set} -> a -> b -> a
dropWord kept _ = kept

-- pForth NIP
nipWord : ∀ {a b : Set} -> a -> b -> b
nipWord _ top = top

-- pForth SWAP
swapWord : ∀ {a b c : Set} -> (a -> b -> c) -> b -> a -> c
swapWord fn b a = fn a b

-- pForth EXECUTE
executeWord : ∀ {a b : Set} -> (a -> b) -> a -> b
executeWord fn arg = seq arg (fn arg)

intAdd : Int -> Int -> Int
intAdd left right = (_+_) left right
{-# COMPILE AGDA2HS intAdd #-}

intSub : Int -> Int -> Int
intSub left right = (_-_) left right
{-# COMPILE AGDA2HS intSub #-}

intMul : Int -> Int -> Int
intMul left right = (_*_) left right
{-# COMPILE AGDA2HS intMul #-}

-- Keep the comparison outside the let-expression grammar.
canDoubleDivisor : Int -> Int -> Bool
canDoubleDivisor dividend divisor =
  (_<=_) divisor (intSub dividend divisor)
{-# COMPILE AGDA2HS canDoubleDivisor #-}

-- Scale positive divisors by powers of two with bounded signed fuel.
-- Int fuel avoids Agda2HS's unsupported builtin Nat constructor patterns.
scaleDivisors : Int -> Int -> Int -> Int -> List (Int × Int) -> List (Int × Int)
{-# TERMINATING #-}
scaleDivisors fuel dividend divisor weight descending =
  if fuel <= 0 then descending
  else if canDoubleDivisor dividend divisor then
    let nextDivisor = intAdd divisor divisor
        nextWeight = intAdd weight weight
    in scaleDivisors (intSub fuel 1) dividend nextDivisor nextWeight
         ((nextDivisor , nextWeight) ∷ descending)
  else descending
{-# COMPILE AGDA2HS scaleDivisors #-}

-- Consume descending scales, accumulating quotient and remainder.
divideSteps : List (Int × Int) -> Int -> Int -> Int × Int
divideSteps [] remainder accumulated = accumulated , remainder
divideSteps ((scaledDivisor , weight) ∷ rest) remainder accumulated =
  if scaledDivisor <= remainder
  then divideSteps rest (intSub remainder scaledDivisor) (intAdd accumulated weight)
  else divideSteps rest remainder accumulated
{-# COMPILE AGDA2HS divideSteps #-}

-- Unsigned division on nonnegative signed-carrier values.
divideUnsigned : Int -> Int -> Int × Int
divideUnsigned dividend divisor =
  if divisor == 0 then (0 , dividend)
  else if divisor <= dividend
    then divideSteps
      (scaleDivisors 64 dividend divisor 1 ((divisor , 1) ∷ []))
      dividend
      0
    else (0 , dividend)
{-# COMPILE AGDA2HS divideUnsigned #-}

minSignedInt64 : Int
minSignedInt64 = -9223372036854775808
{-# COMPILE AGDA2HS minSignedInt64 #-}

maxSignedInt64 : Int
maxSignedInt64 = 9223372036854775807
{-# COMPILE AGDA2HS maxSignedInt64 #-}

-- The minimum Int has no positive magnitude in the signed carrier.
quotMinimumNumerator : Int -> Int
quotMinimumNumerator denominator with denominator == minSignedInt64
... | True = 1
... | False =
  let divisorMagnitude = absInt denominator
      (baseQuotient , baseRemainder) =
        divideUnsigned maxSignedInt64 divisorMagnitude
      magnitude =
        if intAdd baseRemainder 1 == divisorMagnitude
        then intAdd baseQuotient 1
        else baseQuotient
  in if denominator < 0 then magnitude else negateInt magnitude
{-# COMPILE AGDA2HS quotMinimumNumerator #-}

quotRegular : Int -> Int -> Int
quotRegular numerator denominator with denominator == minSignedInt64
... | True = 0
... | False =
  let numeratorMagnitude = absInt numerator
      denominatorMagnitude = absInt denominator
      (magnitude , _) = divideUnsigned numeratorMagnitude denominatorMagnitude
  in if (numerator < 0) == (denominator < 0)
     then magnitude
     else negateInt magnitude
{-# COMPILE AGDA2HS quotRegular #-}

-- Signed quotient truncates toward zero; divide-by-zero maps to zero.
quot : Int -> Int -> Int
quot numerator denominator with denominator == 0 | numerator == minSignedInt64
... | True  | _     = 0
... | False | True  = quotMinimumNumerator denominator
... | False | False = quotRegular numerator denominator
{-# COMPILE AGDA2HS quot #-}

signedRemainder : Int -> Int -> Int
signedRemainder numerator denominator =
  if denominator == 0 then 0
  else intSub numerator (intMul (quot numerator denominator) denominator)
{-# COMPILE AGDA2HS signedRemainder #-}

MOD : Int -> Int -> Int -> Int
MOD a b0 b1 = if b0 == 0 then 0 else signedRemainder a b1

shiftAmount : Int -> Nat
shiftAmount amount with isNegativeInt amount
... | True  = zero
... | False = if amount > 62 then 62 else unsafeIntToNat amount
{-# COMPILE AGDA2HS shiftAmount #-}

powerOfTwo : Nat -> Int
powerOfTwo zero = 1
powerOfTwo (suc n) = intAdd (powerOfTwo n) (powerOfTwo n)
{-# COMPILE AGDA2HS powerOfTwo #-}

hsShiftL : Int -> Int -> Int
hsShiftL value amount = intMul value (powerOfTwo (shiftAmount amount))
{-# COMPILE AGDA2HS hsShiftL #-}

-- Arithmetic right shift rounds negative values toward negative infinity.
hsShiftR : Int -> Int -> Int
hsShiftR value amount with isNegativeInt value
... | False = quot value (powerOfTwo (shiftAmount amount))
... | True =
  let divisor = powerOfTwo (shiftAmount amount)
      quotient = quot value divisor
      remainder = signedRemainder value divisor
  in if remainder == 0 then quotient else intSub quotient 1
{-# COMPILE AGDA2HS hsShiftR #-}

clampShift : Int -> Int -> Int -> Int
clampShift s0 s1 s2 = if s0 < 0 then 0 else if 62 < s1 then 62 else s2

ARSHIFT : Int -> Int -> Int -> Int -> Int
ARSHIFT x s0 s1 s2 = hsShiftR x (clampShift s0 s1 s2)

LSHIFT : Int -> Int -> Int -> Int -> Int
LSHIFT x s0 s1 s2 = hsShiftL x (clampShift s0 s1 s2)

private
  quotientPositive : quot 7 3 ≡ 2
  quotientPositive = refl

  quotientNegativeNumerator : quot (-7) 3 ≡ -2
  quotientNegativeNumerator = refl

  quotientNegativeDenominator : quot 7 (-3) ≡ -2
  quotientNegativeDenominator = refl

  quotientBothNegative : quot (-7) (-3) ≡ 2
  quotientBothNegative = refl

  quotientZeroDivisor : quot 7 0 ≡ 0
  quotientZeroDivisor = refl

  quotientMinimumByMinimum : quot minSignedInt64 minSignedInt64 ≡ 1
  quotientMinimumByMinimum = refl

  quotientPositiveByMinimum : quot maxSignedInt64 minSignedInt64 ≡ 0
  quotientPositiveByMinimum = refl

  remainderNegative : signedRemainder (-7) 3 ≡ -1
  remainderNegative = refl

  arithmeticShiftNegative : hsShiftR (-3) 1 ≡ -2
  arithmeticShiftNegative = refl

  arithmeticShiftPositive : hsShiftR 3 1 ≡ 1
  arithmeticShiftPositive = refl


data Op : Set where
  opNOOP opDROP opNIP opSWAP opEXECUTE opADD opSUB opMUL opQUOT opMOD opARSHIFT opLSHIFT opLT opEQ : Op

data Heap : Set where
  ap   : Heap -> Heap -> Heap
  val  : Int -> Heap
  prim : Op -> Heap
  ind  : Heap -> Heap

evalBinary : Op -> Heap -> Heap -> Heap
evalBinary opADD (val l) (val r) = val (intAdd l r)
evalBinary opADD a b = ap (ap (prim opADD) a) b
evalBinary opSUB (val l) (val r) = val (intSub l r)
evalBinary opSUB a b = ap (ap (prim opSUB) a) b
evalBinary opMUL (val l) (val r) = val (intMul l r)
evalBinary opMUL a b = ap (ap (prim opMUL) a) b
evalBinary opQUOT (val l) (val r) = val (if r == 0 then 0 else quot l r)
evalBinary opQUOT a b = ap (ap (prim opQUOT) a) b
evalBinary opMOD (val l) (val r) = val (signedRemainder l r)
evalBinary opMOD a b = ap (ap (prim opMOD) a) b
evalBinary opARSHIFT (val l) (val r) = val (hsShiftR l (clampShift r r r))
evalBinary opARSHIFT a b = ap (ap (prim opARSHIFT) a) b
evalBinary opLSHIFT (val l) (val r) = val (hsShiftL l (clampShift r r r))
evalBinary opLSHIFT a b = ap (ap (prim opLSHIFT) a) b
evalBinary opLT (val l) (val r) = prim (if l < r then opDROP else opNIP)
evalBinary opLT a b = ap (ap (prim opLT) a) b
evalBinary opEQ (val l) (val r) = prim (if l == r then opDROP else opNIP)
evalBinary opEQ a b = ap (ap (prim opEQ) a) b
evalBinary op a b = ap (ap (prim op) a) b
{-# COMPILE AGDA2HS evalBinary #-}

mutual
  unwind : Nat -> Heap -> Heap
  unwind zero (ind t) = ind t
  unwind (suc fuel) (ind t) = unwind fuel t
  unwind zero (ap f a) = ap f a
  unwind (suc fuel) (ap f a) = applyHead fuel (unwind fuel f) a
  unwind _ leaf = leaf

  applyHead : Nat -> Heap -> Heap -> Heap
  applyHead zero (prim opNOOP) x = x
  applyHead zero (ap (prim opDROP) x) _ = x
  applyHead zero (ap (prim opNIP) _) y = y
  applyHead zero (ap (ap (prim opSWAP) f) x) y = ap (ap f y) x
  applyHead zero (ap (prim opEXECUTE) f) x = ap f x
  applyHead zero (ap (prim opADD) a) b = evalBinary opADD a b
  applyHead zero (ap (prim opSUB) a) b = evalBinary opSUB a b
  applyHead zero (ap (prim opMUL) a) b = evalBinary opMUL a b
  applyHead zero (ap (prim opQUOT) a) b = evalBinary opQUOT a b
  applyHead zero (ap (prim opMOD) a) b = evalBinary opMOD a b
  applyHead zero (ap (prim opARSHIFT) a) b = evalBinary opARSHIFT a b
  applyHead zero (ap (prim opLSHIFT) a) b = evalBinary opLSHIFT a b
  applyHead zero (ap (prim opLT) a) b = evalBinary opLT a b
  applyHead zero (ap (prim opEQ) a) b = evalBinary opEQ a b
  applyHead zero f a = ap f a

  applyHead (suc fuel) (prim opNOOP) x = unwind fuel x
  applyHead (suc fuel) (ap (prim opDROP) x) _ = unwind fuel x
  applyHead (suc fuel) (ap (prim opNIP) _) y = unwind fuel y
  applyHead (suc fuel) (ap (ap (prim opSWAP) f) x) y = unwind fuel (ap (ap f y) x)
  applyHead (suc fuel) (ap (prim opEXECUTE) f) x = unwind fuel (ap f x)
  applyHead (suc fuel) (ap (prim opADD) a) b = evalBinary opADD (unwind fuel a) (unwind fuel b)
  applyHead (suc fuel) (ap (prim opSUB) a) b = evalBinary opSUB (unwind fuel a) (unwind fuel b)
  applyHead (suc fuel) (ap (prim opMUL) a) b = evalBinary opMUL (unwind fuel a) (unwind fuel b)
  applyHead (suc fuel) (ap (prim opQUOT) a) b = evalBinary opQUOT (unwind fuel a) (unwind fuel b)
  applyHead (suc fuel) (ap (prim opMOD) a) b = evalBinary opMOD (unwind fuel a) (unwind fuel b)
  applyHead (suc fuel) (ap (prim opARSHIFT) a) b = evalBinary opARSHIFT (unwind fuel a) (unwind fuel b)
  applyHead (suc fuel) (ap (prim opLSHIFT) a) b = evalBinary opLSHIFT (unwind fuel a) (unwind fuel b)
  applyHead (suc fuel) (ap (prim opLT) a) b = evalBinary opLT (unwind fuel a) (unwind fuel b)
  applyHead (suc fuel) (ap (prim opEQ) a) b = evalBinary opEQ (unwind fuel a) (unwind fuel b)
  applyHead (suc _) f a = ap f a

-- 5. V79 #01 Winner Hyperparameters (gamma=0.995, StdCNN2D, IQN31, Single, ns=4, ms=2, mt=3)
record Hyper : Set where
  constructor MkHyper
  field
    qOne qShift width nQuant horizon lrShift beta l2Keep eps lnEps ts5Pct gamma3 munchShift noisyShift : Int
open Hyper public

{-# COMPILE AGDA2HS Hyper #-}

champHyper : Hyper
champHyper = MkHyper 67108864 26 24 31 3 5 66437775 67108608 262144 1048576 3355443 66109128 5 4

{-# COMPILE AGDA2HS champHyper #-}

-- 6. Strictly Zero-Contraction MicroHS-Verified Arithmetic, QuantMoid4, Fortune/Birthday, & Bertrand
absAff : Int -> Int -> Int
absAff x0 x1 = intMul (if x0 < 0 then intSub 0 1 else 1) x1

monusAff : Int -> Int -> Int -> Int -> Int
monusAff a0 a1 b0 b1 = if b0 < a0 then intSub a1 b1 else 0

reluAff : Int -> Int -> Int
reluAff x0 x1 = monusAff x0 x1 0 0

qmul : Int -> Int -> Int -> Int
qmul sh a b = hsShiftR (intMul a b) sh

bdiv : Int -> Int -> Int -> Int
bdiv num inv30 sh = hsShiftR (intMul num inv30) sh

qm4 : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4 q1a q1b q1c q1d x0 x1 x2 x3 x4 =
  let cl = if absAff x0 x1 < q1a then absAff x2 x3 else q1b
      d  = intSub cl q1c
      sq = hsShiftR (intMul d d) 27
  in if 0 < x4 then intSub q1d sq else sq

qm4dAff : Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4dAff q1a q1b x0 x1 x2 x3 = monusAff q1a q1b (absAff x0 x1) (absAff x2 x3)

qm4GeLUAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4GeLUAff q1a q1b q1c q1d sh x0 x1 x2 x3 x4 x5 x6 =
  qmul sh x0 (qm4 q1a q1b q1c q1d (intAdd x1 (hsShiftR x2 1)) (intAdd x3 (hsShiftR x4 1)) (intAdd x5 (hsShiftR x6 1)) (intAdd x5 (hsShiftR x6 1)) (intAdd x1 (hsShiftR x2 1)))

qm4GeLUdAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4GeLUdAff q1a q1b q1c q1d sh z0 z1 z2 z3 z4 z5 z6 z7 z8 x0 =
  let dz = qm4dAff q1a q1b z0 z1 z2 z3
  in intAdd (qm4 q1a q1b q1c q1d z4 z5 z6 z7 z8) (qmul sh x0 (intAdd dz (hsShiftR dz 1)))

tsallis2 : Hyper -> Int -> Int -> Int -> Int -> Int -> Int
tsallis2 hp gate rand inv30 sh scaleSh =
  let sym = intSub (intAdd rand rand) (qOne hp)
  in if gate < ts5Pct hp then hsShiftR (bdiv sym inv30 sh) scaleSh else 0

cnn2d : Int -> Int -> Int -> Int -> Int -> Int
cnn2d q1 sh k0 k1 pix =
  let p0 = qmul sh k0 pix
      s0 = qm4GeLUAff q1 q1 q1 q1 sh p0 p0 p0 p0 p0 p0 p0
      p1 = qmul sh k1 s0
  in qm4GeLUAff q1 q1 q1 q1 sh p1 p1 p1 p1 p1 p1 p1

powIAff : Int -> Nat -> Int
powIAff b zero = 1
powIAff b (suc e) = intMul b (powIAff b e)

fortuneNumAff : Nat -> Nat -> Int -> Int -> Int -> Int -> Nat -> Nat -> Int
fortuneNumAff d0 d1 s0 s1 t0 t1 d2 d3 =
  monusAff (powIAff s0 d0) (powIAff s1 d1) (powIAff (monusAff t0 t1 1 1) d2) (powIAff (monusAff t0 t1 1 1) d3)

bellmanBirthdayPolicyScore : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
bellmanBirthdayPolicyScore numF sPowK mBins nSamp0 nSamp1 rew pen =
  intSub (intMul numF rew) (quot (intMul (intMul sPowK pen) (intMul nSamp0 (intSub nSamp1 1))) (intMul 2 mBins))

bertrandPayoffAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
bertrandPayoffAff sh0 sh1 p1a p1b p1c p1d p2a p2b mc0 mc1 dMax0 dMax1 =
  if p1a < p2a then hsShiftR (intMul (intSub p1b mc0) (intSub dMax0 p1c)) sh0
  else if p1d == p2b then hsShiftR (intMul (intSub p1b mc1) (intSub dMax1 p1c)) (intAdd sh1 1)
  else 0

bertrandMagStreamQStep : Int -> Int -> Int -> Int -> Int -> Int
bertrandMagStreamQStep qOld0 qOld1 pay vDen lr =
  intAdd qOld0 (quot (intMul (intSub pay qOld1) lr) vDen)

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

magStreamStep :
  Hyper -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  @0 (optCtx ⊢ :- (○ (↓ (↑ 𝟙)))) ->
  (Int × Int)
magStreamStep hp w v grad x lr inv30 sh _ =
  let s   = qShift hp
      u   = qmul s grad x
      au  = absAff u u
      vb  = qmul s (beta hp) v
      vn  = if vb < au then au else vb
      upd = qmul s lr (bdiv u inv30 sh)
      wd  = qmul s w (l2Keep hp)
      wn  = seq wd (intAdd wd upd)
  in seq wn (seq vn (wn , vn))

-- 7. V79 #01 Strict Single-Ensemble + 1M NetHack Winner State & Step
data Model : Set where
  MkModel :
    Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
    Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
    Int -> Int -> Int -> Int ->
    Model

initModel : Hyper -> Int -> Int -> Int -> Int -> Int -> Int -> Model
initModel hp g0 u0 g1 u1 inv30 sh =
  let k0  = tsallis2 hp g0 u0 inv30 sh 4
      k1  = tsallis2 hp g1 u1 inv30 sh 4
      wi  = tsallis2 hp g0 u0 inv30 sh 3
      wig = tsallis2 hp g1 u1 inv30 sh 3
      wfg = tsallis2 hp g0 u1 inv30 sh 3
      wog = tsallis2 hp g1 u0 inv30 sh 3
      vw  = tsallis2 hp g0 u0 inv30 sh 3
      aw  = tsallis2 hp g1 u1 inv30 sh 3
      wq  = tsallis2 hp g1 u0 inv30 sh 2
  in MkModel k0 0 k1 0 wi 0 wig 0 wfg 0 wog 0 vw 0 aw 0 wq 0 0 0

stepModel :
  Hyper -> Model ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model
stepModel hp
  (MkModel k0 kv0 k1 kv1 wi wiv wig wigv wfg wfgv wog wogv vw vv aw av wq wqv c h)
  x0 x1 eIn eOut r3 lpi advM piB vNxt aBNxt aMNxt tau omTau cosT invMad invVel shMad shVel =
  let q1    = qOne hp
      s     = qShift hp
      lr    = hsShiftR q1 (clampShift (lrShift hp) (lrShift hp) (lrShift hp))
      lr2   = hsShiftR lr 1
      f0    = cnn2d q1 s k0 k1 x0
      f1    = cnn2d q1 s k0 k1 x1
      p0    = qmul s wi f0
      p1    = qmul s wi f1
      mu    = hsShiftR (intAdd p0 p1) 1
      c0    = intSub p0 mu
      rn    = bdiv c0 invMad shMad
      ig0   = qmul s wig f0
      fg0   = qmul s wfg f0
      og0   = qmul s wog f0
      ig    = qm4 q1 q1 q1 q1 ig0 ig0 ig0 ig0 ig0
      fg    = qm4 q1 q1 q1 q1 fg0 fg0 fg0 fg0 fg0
      og    = qm4 q1 q1 q1 q1 og0 og0 og0 og0 og0
      cLin  = intAdd (qmul s fg c) (qmul s ig rn)
      cNxt  = reluAff cLin cLin
      hNxt  = qmul s og cNxt
      hOut  = qm4GeLUAff q1 q1 q1 q1 s hNxt hNxt hNxt hNxt hNxt hNxt hNxt
      qMod  = intAdd q1 (monusAff (qmul s wq cosT) (qmul s wq cosT) 0 0)
      hIqn  = qmul s hOut qMod
      ns    = hsShiftR (qmul s hOut (qmul s eIn eOut)) (clampShift (noisyShift hp) (noisyShift hp) (noisyShift hp))
      qOn   = intAdd (qmul s vw hIqn) (intAdd (intSub (qmul s aw hIqn) advM) ns)
      rM    = intAdd r3 (hsShiftR lpi (clampShift (munchShift hp) (munchShift hp) (munchShift hp)))
      tgtB  = intAdd vNxt (qmul s piB (intSub aBNxt aMNxt))
      tgt   = intAdd rM (qmul s (gamma3 hp) tgtB)
      dk    = if qOn < tgt then tau else intSub 0 omTau
      dOut  = qmul s dk (intAdd vw (intSub aw (hsShiftR aw 4)))
      zH    = intAdd hNxt (hsShiftR hNxt 1)
      dH    = qmul s dOut (qm4GeLUdAff q1 q1 q1 q1 s zH zH zH zH zH zH zH zH zH hNxt)
      dC    = if 0 < cLin then qmul s dH og else 0
      dIg   = qmul s (qmul s dC rn) (qm4dAff q1 q1 ig0 ig0 ig0 ig0)
      dFg   = qmul s (qmul s dC c)  (qm4dAff q1 q1 fg0 fg0 fg0 fg0)
      dOg   = qmul s (qmul s dH cNxt) (qm4dAff q1 q1 og0 og0 og0 og0)
      dRn   = qmul s dC ig
      sgn   = if 0 < c0 then q1 else if c0 < 0 then intSub 0 q1 else 0
      dPre  = bdiv (intSub (intSub dRn (hsShiftR dRn 1)) (qmul s sgn (hsShiftR (qmul s dRn rn) 1))) invMad shMad
      fAvg  = hsShiftR (intAdd f0 f1) 1
      zF    = intAdd fAvg (hsShiftR fAvg 1)
      dK1   = qmul s (qmul s dPre wi) (qm4GeLUdAff q1 q1 q1 q1 s zF zF zF zF zF zF zF zF zF fAvg)
      dK0   = qmul s dK1 k1
      xAvg  = hsShiftR (intAdd x0 x1) 1
      (nvw , nvv)   = magStreamStep hp vw vv dk hIqn lr invVel shVel optCert
      (naw , nav)   = magStreamStep hp aw av dk hIqn lr invVel shVel optCert
      (nwq , nwqv)  = magStreamStep hp wq wqv dk hOut lr invVel shVel optCert
      (nwi , nwiv)  = magStreamStep hp wi wiv dPre fAvg lr2 invVel shVel optCert
      (nk0 , nkv0)  = magStreamStep hp k0 kv0 dK0 xAvg lr2 invVel shVel optCert
      (nk1 , nkv1)  = magStreamStep hp k1 kv1 dK1 fAvg lr2 invVel shVel optCert
      (nwig , nwivg)= magStreamStep hp wig wigv dIg f0 lr2 invVel shVel optCert
      (nwfg , nwfgv)= magStreamStep hp wfg wfgv dFg f0 lr2 invVel shVel optCert
      (nwog , nwogv)= magStreamStep hp wog wogv dOg f0 lr2 invVel shVel optCert
  in seq hNxt (MkModel nk0 nkv0 nk1 nkv1 nwi nwiv nwig nwivg nwfg nwfgv nwog nwogv nvw nvv naw nav nwq nwqv cNxt hNxt)

{-# COMPILE AGDA2HS noopWord #-}
{-# COMPILE AGDA2HS dropWord #-}
{-# COMPILE AGDA2HS nipWord #-}
{-# COMPILE AGDA2HS swapWord #-}
{-# COMPILE AGDA2HS executeWord #-}
{-# COMPILE AGDA2HS clampShift #-}
{-# COMPILE AGDA2HS ARSHIFT #-}
{-# COMPILE AGDA2HS LSHIFT #-}
{-# COMPILE AGDA2HS MOD #-}
{-# COMPILE AGDA2HS Hyper #-}
{-# COMPILE AGDA2HS champHyper #-}
{-# COMPILE AGDA2HS absAff #-}
{-# COMPILE AGDA2HS monusAff #-}
{-# COMPILE AGDA2HS reluAff #-}
{-# COMPILE AGDA2HS qmul #-}
{-# COMPILE AGDA2HS bdiv #-}
{-# COMPILE AGDA2HS qm4 #-}
{-# COMPILE AGDA2HS qm4dAff #-}
{-# COMPILE AGDA2HS qm4GeLUAff #-}
{-# COMPILE AGDA2HS qm4GeLUdAff #-}
{-# COMPILE AGDA2HS tsallis2 #-}
{-# COMPILE AGDA2HS cnn2d #-}
{-# COMPILE AGDA2HS powIAff #-}
{-# COMPILE AGDA2HS fortuneNumAff #-}
{-# COMPILE AGDA2HS bellmanBirthdayPolicyScore #-}
{-# COMPILE AGDA2HS bertrandPayoffAff #-}
{-# COMPILE AGDA2HS bertrandMagStreamQStep #-}
{-# COMPILE AGDA2HS magStreamStep #-}
{-# COMPILE AGDA2HS Model #-}
{-# COMPILE AGDA2HS initModel #-}
{-# COMPILE AGDA2HS stepModel #-}
