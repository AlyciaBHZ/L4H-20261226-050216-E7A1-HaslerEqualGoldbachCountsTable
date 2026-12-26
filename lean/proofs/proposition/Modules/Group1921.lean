import Tables
open Hasler
lemma block1601 (k : ℕ) (a : 1601 ≤ k) (b : k < 1681) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 1601 80 (by decide) (by decide +kernel) k a b
lemma block1681 (k : ℕ) (a : 1681 ≤ k) (b : k < 1761) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 1681 80 (by decide) (by decide +kernel) k a b
lemma block1761 (k : ℕ) (a : 1761 ≤ k) (b : k < 1841) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 1761 80 (by decide) (by decide +kernel) k a b
lemma block1841 (k : ℕ) (a : 1841 ≤ k) (b : k < 1921) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 1841 80 (by decide) (by decide +kernel) k a b
lemma block1921 (k : ℕ) (a : 1921 ≤ k) (b : k < 1973) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 1921 52 (by decide) (by decide +kernel) k a b
