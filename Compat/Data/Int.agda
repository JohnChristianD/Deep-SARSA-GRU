{-# OPTIONS --erasure #-}

module Compat.Data.Int where

open import Haskell.Prelude
open import Haskell.Prim using (monusNat)

-- Both names use the base library's signed 64-bit carrier.  The learner
-- enforces its narrower Q6.26 range at the fixed-point boundary.
Int32 : Type
Int32 = Int
{-# COMPILE AGDA2HS Int32 #-}

Int64 : Type
Int64 = Int
{-# COMPILE AGDA2HS Int64 #-}

fromIntegral : Int32 → Int64
fromIntegral value = value
{-# COMPILE AGDA2HS fromIntegral #-}

-- Build descending powers of two times divisor.  The guard
-- divisor <= dividend - divisor proves doubling stays within dividend,
-- so each Int addition remains in the nonnegative signed range.
scaleDivisors : Nat → Int → Int → Int → List (Int × Int) → List (Int × Int)
{-# TERMINATING #-}
scaleDivisors fuel dividend divisor weight descending =
  if fuel == 0
  then descending
  else if divisor <= (dividend - divisor)
    then scaleDivisors (monusNat fuel 1) dividend
           (divisor + divisor)
           (weight + weight)
           ((divisor + divisor , weight + weight) ∷ descending)
    else descending
{-# COMPILE AGDA2HS scaleDivisors #-}

private
  scaleDivisorsZeroFuel : scaleDivisors 0 5 1 1 [] ≡ []
  scaleDivisorsZeroFuel = refl

  scaleDivisorsOneFuel : scaleDivisors 1 5 1 1 [] ≡ ((2 , 2) ∷ [])
  scaleDivisorsOneFuel = refl

-- Consume scales from largest to smallest, returning quotient and remainder.
divideSteps : List (Int × Int) → Int → Int → Int × Int
divideSteps [] remainder accumulated = accumulated , remainder
divideSteps ((scaledDivisor , weight) ∷ rest) remainder accumulated =
  if scaledDivisor <= remainder
  then divideSteps rest (remainder - scaledDivisor) (accumulated + weight)
  else divideSteps rest remainder accumulated
{-# COMPILE AGDA2HS divideSteps #-}

-- Unsigned division over nonnegative signed-carrier values.  At most 64
-- doubling steps are needed for a 64-bit dividend; the descending pass is
-- structurally bounded by the resulting list.
divideUnsigned : Int → Int → Int × Int
divideUnsigned dividend divisor =
  if divisor == 0
  then 0 , dividend
  else if divisor <= dividend
    then divideSteps
      (scaleDivisors 64 dividend divisor 1 ((divisor , 1) ∷ []))
      dividend
      0
    else 0 , dividend
{-# COMPILE AGDA2HS divideUnsigned #-}

minSignedInt64 : Int
minSignedInt64 = -9223372036854775808

maxSignedInt64 : Int
maxSignedInt64 = 9223372036854775807

-- Signed quotient truncates toward zero.  The minimum signed value is
-- handled separately because its positive magnitude is outside Int64.
quotMinimumNumerator : Int → Int
quotMinimumNumerator denominator with denominator == minSignedInt64
... | True = 1
... | False =
  let divisorMagnitude = abs denominator
      (baseQuotient , baseRemainder) =
        divideUnsigned maxSignedInt64 divisorMagnitude
      magnitude =
        if baseRemainder + 1 == divisorMagnitude
        then baseQuotient + 1
        else baseQuotient
  in if denominator < 0 then magnitude else negate magnitude
{-# COMPILE AGDA2HS quotMinimumNumerator #-}

quotRegular : Int → Int → Int
quotRegular numerator denominator with denominator == minSignedInt64
... | True = 0
... | False =
  let numeratorMagnitude = abs numerator
      denominatorMagnitude = abs denominator
      (magnitude , _) =
        divideUnsigned numeratorMagnitude denominatorMagnitude
  in if (numerator < 0) == (denominator < 0)
     then magnitude
     else negate magnitude
{-# COMPILE AGDA2HS quotRegular #-}

quot : Int64 → Int64 → Int64
quot numerator denominator with denominator == 0
... | True = 0
... | False with numerator == minSignedInt64
...   | True = quotMinimumNumerator denominator
...   | False = quotRegular numerator denominator
{-# COMPILE AGDA2HS quot #-}

private
  quotientPositive : quot 7 3 ≡ 2
  quotientPositive = refl

  quotNegativeNumeratorTruncatesTowardZero : quot (-7) 3 ≡ -2
  quotNegativeNumeratorTruncatesTowardZero = refl

  quotNegativeDenominatorTruncatesTowardZero : quot 7 (-3) ≡ -2
  quotNegativeDenominatorTruncatesTowardZero = refl

  quotBothNegative : quot (-7) (-3) ≡ 2
  quotBothNegative = refl

  quotZeroDenominator : quot 7 0 ≡ 0
  quotZeroDenominator = refl

  quotMinimumByMinimum : quot minSignedInt64 minSignedInt64 ≡ 1
  quotMinimumByMinimum = refl

  quotPositiveByMinimum : quot maxSignedInt64 minSignedInt64 ≡ 0
  quotPositiveByMinimum = refl
