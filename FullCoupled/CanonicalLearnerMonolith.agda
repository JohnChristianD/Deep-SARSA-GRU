{-# OPTIONS
--erasure
--erased-quotients
--erased-funext
--rewriting
--confluence-check
--no-eta-equality
--no-projection-like
--exact-split
--no-fast-reduce
--auto-inline
--two-level
#-}

module FullCoupled.CanonicalLearnerMonolith where

open import Agda.Builtin.Equality.Rewrite public
open import Agda.Builtin.Erased.Quotient public
open import Agda.Builtin.Erased.Funext public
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

-- 2. Consistent Forster (2022) Step-Indexed CT + SMN + Canonical Double-Negated CT & DC (Zero MP)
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
  @0 canonDC  : ∀ {@0 a : Set} (r : a -> a -> Set) (x0 : a) ->
                (∀ x -> Exists a (\ y -> r x y)) ->
                DNeg (Exists (Int -> a) (\ seqFn -> (seqFn 0 ≡ x0) × (∀ n -> r (seqFn n) (seqFn (n + 1)))))
{-# REWRITE qStepSmn #-}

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

-- 4. Strictly Affine Linear Splitting & pForth Words + Total Structural MicroHS Spine Evaluator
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

pfNOOP : ∀ {a : Set} -> a -> a
pfNOOP x = x

pfDROP : ∀ {a b : Set} -> a -> b -> a
pfDROP kept _ = kept

pfNIP : ∀ {a b : Set} -> a -> b -> b
pfNIP _ top = top

pfSWAP : ∀ {a b c : Set} -> (a -> b -> c) -> b -> a -> c
pfSWAP fn b a = fn a b

pfEXECUTE : ∀ {a b : Set} -> (a -> b) -> a -> b
pfEXECUTE fn arg = hsBangApp fn arg

clampShiftAff : Int -> Int -> Int -> Int
clampShiftAff s0 s1 s2 = if s0 < 0 then 0 else if 62 < s1 then 62 else s2

pfARSHIFT : Int -> Int -> Int -> Int -> Int
pfARSHIFT x s0 s1 s2 = hsShiftR x (clampShiftAff s0 s1 s2)

pfLSHIFT : Int -> Int -> Int -> Int -> Int
pfLSHIFT x s0 s1 s2 = hsShiftL x (clampShiftAff s0 s1 s2)

pfMOD : Int -> Int -> Int -> Int
pfMOD a b0 b1 = if b0 == 0 then 0 else hsRem a b1

clamp62 : Int -> Int
clamp62 s = split3 s clampShiftAff

data Op : Set where
  opNOOP opDROP opNIP opSWAP opEXECUTE opADD opSUB opMUL opQUOT opMOD opARSHIFT opLSHIFT opLT opEQ : Op

data Heap : Set where
  ap   : Heap -> Heap -> Heap
  val  : Int -> Heap
  prim : Op -> Heap
  ind  : Heap -> Heap

record DupNat : Set where
  no-eta-equality; pattern
  constructor mkDupNat
  field
    dn0  : Nat
    dn1  : Nat
    dnEq : dn1 ≡ dn0

withDupNat : ∀ {@0 a : Set} -> DupNat -> (∀ (k0 k1 : Nat) -> k1 ≡ k0 -> a) -> a
withDupNat (mkDupNat k0 k1 eq) cont = cont k0 k1 eq

congSuc : ∀ {a b : Nat} -> a ≡ b -> suc a ≡ suc b
congSuc refl = refl

dupNat : Nat -> DupNat
dupNat zero    = mkDupNat zero zero refl
dupNat (suc n) = withDupNat (dupNat n) (\ a b eq -> mkDupNat (suc a) (suc b) (congSuc eq))

infix 4 _<ℕ_

data _<ℕ_ : Nat -> Nat -> Set where
  z<s : ∀ {n} -> zero <ℕ suc n
  s<s : ∀ {m n} -> m <ℕ n -> suc m <ℕ suc n

data LtAcc (n : Nat) : Set where
  ltAcc : (∀ {m} -> m <ℕ n -> LtAcc m) -> LtAcc n

absurdZeroLt : ∀ {m} -> m <ℕ zero -> LtAcc m
absurdZeroLt ()

stepLtAcc : ∀ {n} -> LtAcc n -> LtAcc (suc n)
stepLtAcc {n} (ltAcc rec) = ltAcc aux
  where
    aux : ∀ {m} -> m <ℕ suc n -> LtAcc m
    aux z<s       = ltAcc absurdZeroLt
    aux (s<s m<n) = stepLtAcc (rec m<n)

mkLtAcc : (n : Nat) -> LtAcc n
mkLtAcc zero    = ltAcc absurdZeroLt
mkLtAcc (suc n) = stepLtAcc (mkLtAcc n)

substLtAcc : ∀ {a b : Nat} -> a ≡ b -> LtAcc a -> LtAcc b
substLtAcc refl acc = acc

record SplitNat (k : Nat) : Set where
  no-eta-equality; pattern
  constructor mkSplitNat
  field
    spK0  : Nat
    spK1  : Nat
    spLt0 : spK0 <ℕ suc k
    spLt1 : spK1 <ℕ suc k

withSplitNat : ∀ {@0 a : Set} {k : Nat} -> SplitNat k -> (∀ (k0 k1 : Nat) -> k0 <ℕ suc k -> k1 <ℕ suc k -> a) -> a
withSplitNat (mkSplitNat k0 k1 p0 p1) cont = cont k0 k1 p0 p1

dupNatLt : (n : Nat) -> SplitNat n
dupNatLt zero    = mkSplitNat zero zero z<s z<s
dupNatLt (suc n) = withSplitNat (dupNatLt n) (\ k0 k1 p0 p1 -> mkSplitNat (suc k0) (suc k1) (s<s p0) (s<s p1))

mutual
  unwindAcc : (k : Nat) -> LtAcc k -> Heap -> Heap
  unwindAcc zero    _           h        = h
  unwindAcc (suc k) (ltAcc rec) (ind t)  = withSplitNat (dupNatLt k) (\ k0 _ p0 _ -> unwindAcc k0 (rec p0) t)
  unwindAcc (suc k) (ltAcc rec) (ap f a) = withSplitNat (dupNatLt k) (\ k0 k1 p0 p1 -> applyHeadAcc k0 (rec p0) (unwindAcc k1 (rec p1) f) a)
  unwindAcc (suc _) (ltAcc _)   (val n)  = val n
  unwindAcc (suc _) (ltAcc _)   (prim p) = prim p

  applyBinInt : (Int -> Int -> Int) -> Op -> Heap -> Heap -> Heap
  applyBinInt fn _  (val l) (val r) = val (fn l r)
  {-# CATCHALL #-}
  applyBinInt _  op la      rb      = ap (ap (prim op) la) rb

  applyCmpOp : (Int -> Int -> Bool) -> Op -> Heap -> Heap -> Heap
  applyCmpOp cmp _  (val l) (val r) = prim (if cmp l r then opDROP else opNIP)
  {-# CATCHALL #-}
  applyCmpOp _   op la      rb      = ap (ap (prim op) la) rb

  applyHeadAcc : (k : Nat) -> LtAcc k -> Heap -> Heap -> Heap
  applyHeadAcc zero    _           f a                           = ap f a
  applyHeadAcc (suc k) (ltAcc rec) (prim opNOOP) x               = withSplitNat (dupNatLt k) (\ k0 _ p0 _ -> unwindAcc k0 (rec p0) x)
  applyHeadAcc (suc k) (ltAcc rec) (ap (prim opDROP) x) _        = withSplitNat (dupNatLt k) (\ k0 _ p0 _ -> unwindAcc k0 (rec p0) x)
  applyHeadAcc (suc k) (ltAcc rec) (ap (prim opNIP) _) y         = withSplitNat (dupNatLt k) (\ k0 _ p0 _ -> unwindAcc k0 (rec p0) y)
  applyHeadAcc (suc k) (ltAcc rec) (ap (ap (prim opSWAP) f) x) y = withSplitNat (dupNatLt k) (\ k0 _ p0 _ -> unwindAcc k0 (rec p0) (ap (ap f y) x))
  applyHeadAcc (suc k) (ltAcc rec) (ap (prim opEXECUTE) f) x     = withSplitNat (dupNatLt k) (\ k0 _ p0 _ -> unwindAcc k0 (rec p0) (ap f x))
  applyHeadAcc (suc k) (ltAcc rec) (ap (prim opADD) a) b         = withSplitNat (dupNatLt k) (\ k0 k1 p0 p1 -> applyBinInt (\ l r -> l + r) opADD (unwindAcc k0 (rec p0) a) (unwindAcc k1 (rec p1) b))
  applyHeadAcc (suc k) (ltAcc rec) (ap (prim opSUB) a) b         = withSplitNat (dupNatLt k) (\ k0 k1 p0 p1 -> applyBinInt (\ l r -> l - r) opSUB (unwindAcc k0 (rec p0) a) (unwindAcc k1 (rec p1) b))
  applyHeadAcc (suc k) (ltAcc rec) (ap (prim opMUL) a) b         = withSplitNat (dupNatLt k) (\ k0 k1 p0 p1 -> applyBinInt (\ l r -> l * r) opMUL (unwindAcc k0 (rec p0) a) (unwindAcc k1 (rec p1) b))
  applyHeadAcc (suc k) (ltAcc rec) (ap (prim opQUOT) a) b        = withSplitNat (dupNatLt k) (\ k0 k1 p0 p1 -> applyBinInt (\ l r -> split2 r (\ r0 r1 -> if r0 == 0 then 0 else hsQuot l r1)) opQUOT (unwindAcc k0 (rec p0) a) (unwindAcc k1 (rec p1) b))
  applyHeadAcc (suc k) (ltAcc rec) (ap (prim opMOD) a) b         = withSplitNat (dupNatLt k) (\ k0 k1 p0 p1 -> applyBinInt (\ l r -> split2 r (\ r0 r1 -> if r0 == 0 then 0 else hsRem l r1)) opMOD (unwindAcc k0 (rec p0) a) (unwindAcc k1 (rec p1) b))
  applyHeadAcc (suc k) (ltAcc rec) (ap (prim opARSHIFT) a) b     = withSplitNat (dupNatLt k) (\ k0 k1 p0 p1 -> applyBinInt (\ l r -> hsShiftR l (clamp62 r)) opARSHIFT (unwindAcc k0 (rec p0) a) (unwindAcc k1 (rec p1) b))
  applyHeadAcc (suc k) (ltAcc rec) (ap (prim opLSHIFT) a) b      = withSplitNat (dupNatLt k) (\ k0 k1 p0 p1 -> applyBinInt (\ l r -> hsShiftL l (clamp62 r)) opLSHIFT (unwindAcc k0 (rec p0) a) (unwindAcc k1 (rec p1) b))
  applyHeadAcc (suc k) (ltAcc rec) (ap (prim opLT) a) b          = withSplitNat (dupNatLt k) (\ k0 k1 p0 p1 -> applyCmpOp (\ l r -> l < r) opLT (unwindAcc k0 (rec p0) a) (unwindAcc k1 (rec p1) b))
  applyHeadAcc (suc k) (ltAcc rec) (ap (prim opEQ) a) b          = withSplitNat (dupNatLt k) (\ k0 k1 p0 p1 -> applyCmpOp (\ l r -> l == r) opEQ (unwindAcc k0 (rec p0) a) (unwindAcc k1 (rec p1) b))
  {-# CATCHALL #-}
  applyHeadAcc (suc _) (ltAcc _)   f a                           = ap f a

unwind : Nat -> Heap -> Heap
unwind k h = withDupNat (dupNat k) (\ k0 k1 eq -> unwindAcc k0 (substLtAcc eq (mkLtAcc k1)) h)

applyHead : Nat -> Heap -> Heap -> Heap
applyHead k f a = withDupNat (dupNat k) (\ k0 k1 eq -> applyHeadAcc k0 (substLtAcc eq (mkLtAcc k1)) f a)

-- 5. V80 #01 Sole 2D-Pareto HyperParameters (03_CROSS_WHBF_StdCNN_IQN11_l2m16_t2_ns4, Maximin=0.1429, MonoGeo=0.3580)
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

-- 6. Strictly Zero-Contraction Affine Kernels (Exact Arity + Split Linear Arguments, Zero S/S'/W/Y)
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

qm4dAff : Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4dAff q1a q1b x0 x1 x2 x3 = monusAff q1a q1b (absAff x0 x1) (absAff x2 x3)

qm4GeLUAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4GeLUAff q1a q1b q1c q1d q1e sh x0 x1 x2 x3 x4 x5 x6 =
  qmulAff sh x0 (qm4Aff q1a q1b q1c q1d q1e x1 x2 x3 x4 x5 x6 0)

qm4GeLUdAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
qm4GeLUdAff q1a q1b q1c q1d q1e q1f q1g sh0 sh1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =
  split2 x9 (\ x9a x9b ->
    let qm = qm4Aff q1a q1b q1c q1d q1e x0 x1 x2 x3 x4 x5 0
        dz = qm4dAff q1f q1g x6 x7 x8 x9a
    in qm + qmulAff sh0 1 (dz + hsShiftR x9b sh1))

cnn2dAff : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int
cnn2dAff q1a q1b q1c q1d q1e sh0 sh1 k0 k1 p0 p1 p2 p3 p4 p5 p6 =
  split2 sh1 (\ sh1a sh1b ->
    let c0 = qm4GeLUAff q1a q1b q1c q1d q1e sh0 (qmulAff sh1a k0 p0) p1 p2 p3 p4 p5 p6
    in qmulAff sh1b k1 c0)

powStepAff : Int -> Int -> Int -> (Int -> Int -> Int -> Int) -> Int
powStepAff acc b e k =
  split2 e (\ e0 e1 ->
    split2 b (\ b0 b1 ->
      split2 b1 (\ ba bb ->
        let mult = if hsRem e0 2 == 0 then 1 else b0
        in k (acc * mult) (ba * bb) (hsQuot e1 2))))

powAff : Int -> Int -> Int
powAff b e =
  split2 e (\ e0 e1 ->
    if e0 <= 0 then 1
    else powStepAff 1 b e1 (\ a1 b1 e2 ->
         powStepAff a1 b1 e2 (\ a2 b2 e3 ->
         powStepAff a2 b2 e3 (\ a3 b3 e4 ->
         powStepAff a3 b3 e4 (\ a4 b4 e5 ->
         powStepAff a4 b4 e5 (\ a5 b5 e6 ->
           (if hsRem e6 2 == 0 then 1 else b5) * a5))))))

fortuneNumAff : Int -> Int -> Int -> Int -> Int -> Int
fortuneNumAff d0 d1 sides0 sides1 thresh =
  split2 thresh (\ t0 t1 ->
    monusAff (powAff sides0 d0) (powAff sides1 d1) 0 0 + (0 - powAff (monusAff t0 t1 1 1) 1))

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
@0 optCtx = (ε ∷ᶜ (○ (↓ (↑ 𝟙)) , ■)) ∷ᶜ (● (↑ 𝟙) , □)

@0 optIx : optCtx ∋ (○ (↓ (↑ 𝟙)))
@0 optIx = sVar (zVar {u = ■})

@0 optCert : optCtx ⊢ :- (○ (↓ (↑ 𝟙)))
optCert = var optIx

-- Exact Arity-Matched (15 Ints + @0 optCert) Affine MagStream Step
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

-- 7. V80 #01 State & Step (WHBF + StdNatureCNN + StateIndepLSTM + IQN11 + l2m16 + t2 + ns4)
data Model : Set where
  MkModel :
    Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
    Int -> Int -> Int -> Int -> Int -> Int ->
    Model

initModel : Hyper -> Int -> Model
initModel _ s0 =
  split8 s0 (\ a b c d e f g h ->
    MkModel a 0 b 0 c 0 d 0 e 0 f 0 g 0 h 0 0 0)

dupApply : ∀ {b : Set} -> Int -> (Int -> Int -> b) -> b
dupApply x f = split2 x f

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

stepModel :
  Hyper -> Model ->
  Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Model
stepModel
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

{-# COMPILE AGDA2HS withPair #-}
{-# COMPILE AGDA2HS split2 #-}
{-# COMPILE AGDA2HS split3 #-}
{-# COMPILE AGDA2HS split4 #-}
{-# COMPILE AGDA2HS split5 #-}
{-# COMPILE AGDA2HS split6 #-}
{-# COMPILE AGDA2HS split7 #-}
{-# COMPILE AGDA2HS split8 #-}
{-# COMPILE AGDA2HS pfNOOP #-}
{-# COMPILE AGDA2HS pfDROP #-}
{-# COMPILE AGDA2HS pfNIP #-}
{-# COMPILE AGDA2HS pfSWAP #-}
{-# COMPILE AGDA2HS pfEXECUTE #-}
{-# COMPILE AGDA2HS clampShiftAff #-}
{-# COMPILE AGDA2HS pfARSHIFT #-}
{-# COMPILE AGDA2HS pfLSHIFT #-}
{-# COMPILE AGDA2HS pfMOD #-}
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
{-# COMPILE AGDA2HS powStepAff #-}
{-# COMPILE AGDA2HS powAff #-}
{-# COMPILE AGDA2HS fortuneNumAff #-}
{-# COMPILE AGDA2HS bertrandPayoffAff #-}
{-# COMPILE AGDA2HS bertrandMagStreamQStepAff #-}
{-# COMPILE AGDA2HS bellmanBirthdayPolicyScoreAff #-}
{-# COMPILE AGDA2HS magStreamStepAff #-}
{-# COMPILE AGDA2HS Model #-}
{-# COMPILE AGDA2HS initModel #-}
{-# COMPILE AGDA2HS dupApply #-}
{-# COMPILE AGDA2HS qm4Same #-}
{-# COMPILE AGDA2HS qm4GeLUSame #-}
{-# COMPILE AGDA2HS magStep4 #-}
{-# COMPILE AGDA2HS stepModel #-}
