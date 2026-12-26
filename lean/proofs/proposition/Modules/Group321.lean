import Tables
open Hasler
lemma block1 (k : ℕ) (a : 1 ≤ k) (b : k < 81) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 1 80 (by decide) (by decide +kernel) k a b
lemma block81 (k : ℕ) (a : 81 ≤ k) (b : k < 161) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 81 80 (by decide) (by decide +kernel) k a b
lemma block161 (k : ℕ) (a : 161 ≤ k) (b : k < 241) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 161 80 (by decide) (by decide +kernel) k a b
lemma block241 (k : ℕ) (a : 241 ≤ k) (b : k < 321) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 241 80 (by decide) (by decide +kernel) k a b
lemma block321 (k : ℕ) (a : 321 ≤ k) (b : k < 401) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 321 80 (by decide) (by decide +kernel) k a b
