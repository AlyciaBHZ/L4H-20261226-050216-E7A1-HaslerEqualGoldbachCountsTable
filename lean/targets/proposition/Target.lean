import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finset.Card

def oddPairCount (k : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter fun p =>
    3 ≤ p ∧ Nat.Prime p ∧ Nat.Prime (2 * k - p)).card

def haslerIndices : List ℕ :=
  [1,3,7,8,9,11,12,17,37,58,88,103,112,118,160,196,226,247,277,283,343,
   382,415,455,463,502,523,532,553,592,598,613,652,667,670,682,697,751,
   770,817,895,901,1012,1018,1048,1123,1153,1198,1318,1393,1420,1708,1831,1942,1972]

def wishpool_target_prop : Prop :=
  haslerIndices.length = 55 ∧ haslerIndices.Pairwise (· < ·) ∧
  ∀ k : ℕ, 1 ≤ k → k ≤ 1972 →
    (oddPairCount k = oddPairCount (k + 1) ↔ k ∈ haslerIndices)
