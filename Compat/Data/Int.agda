{-# OPTIONS --erasure #-}

module Compat.Data.Int where

open import Haskell.Prelude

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
scaleDivisors zero _ _ _ descending = descending
scaleDivisors (suc fuel) dividend divisor weight descending =
  if divisor <= dividend - divisor
  then
    let nextDivisor = divisor + divisor
        nextWeight = weight + weight
    in scaleDivisors fuel dividend nextDivisor nextWeight
         ((nextDivisor , nextWeight) ∷ descending)
  else descending
{-# COMPILE AGDA2HS scaleDivisors #-}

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
quot : Int64 → Int64 → Int64
quot numerator denominator =
  if denominator == 0
  then 0
  else if numerator == minSignedInt64
    then if denominator == minSignedInt64
      then 1
      else
        let divisorMagnitude = abs denominator
            (baseQuotient , baseRemainder) =
              divideUnsigned maxSignedInt64 divisorMagnitude
            magnitude =
              if baseRemainder + 1 == divisorMagnitude
              then baseQuotient + 1
              else baseQuotient
        in if denominator < 0 then magnitude else negate magnitude
    else if denominator == minSignedInt64
      then 0
      else
        let numeratorMagnitude = abs numerator
            denominatorMagnitude = abs denominator
            (magnitude , _) =
              divideUnsigned numeratorMagnitude denominatorMagnitude
        in if (numerator < 0) == (denominator < 0)
           then magnitude
           else negate magnitude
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

  quotMinimumByTwo : quot minSignedInt64 2 ≡ -4611686018427387904
  quotMinimumByTwo = refl

  quotMinimumByNegativeOneWraps : quot minSignedInt64 (-1) ≡ minSignedInt64
  quotMinimumByNegativeOneWraps = refl

  quotMinimumByMinimum : quot minSignedInt64 minSignedInt64 ≡ 1
  quotMinimumByMinimum = refl

  quotPositiveByMinimum : quot maxSignedInt64 minSignedInt64 ≡ 0
  quotPositiveByMinimum = refl
