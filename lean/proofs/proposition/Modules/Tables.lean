import Bits
import Core
namespace Hasler
def join : List ℕ → ℕ
  | [] => 0
  | i :: l => (1 <<< i) ||| join l

lemma singleton_bit (a i : ℕ) : ((1 : ℕ) <<< a).testBit i = true ↔ a = i := by
  simp [Nat.shiftLeft_eq,Nat.testBit_two_pow]

lemma cut (n k i : ℕ) (h : i < k) : (n % (1 <<< k)).testBit i = n.testBit i := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow]
  simp [h]

lemma join_mem (l : List ℕ) (i : ℕ) : (join l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [join]
  | cons a l ih => rw [join,Nat.testBit_or,Bool.or_eq_true,singleton_bit,ih,List.mem_cons,eq_comm (a:=a) (b:=i)]

lemma mem (i : ℕ) (hi : i ≤ 1973) : i ∈ ps ↔ mask.testBit i = true := by
  have e : join ps = mask % (1 <<< 1974) := by decide +kernel
  rw [← join_mem,e,cut _ _ _ (by omega)]

def cnt (i : ℕ) := scan mask i ps

lemma eq_count (i : ℕ) (hi : i ≤ 1973) : cnt i = oddPairCount i :=
  correct mask i ps ascending primeBits mem low hi

def verify (start : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,a =>
    let b := cnt (start+n)
    decide ((b = a) ↔ (start+n ∈ haslerIndices)) && verify start n b

lemma result (start n : ℕ) (l : start+n ≤ 1973)
    (h : verify start n (cnt (start+n)) = true)
    (i : ℕ) (a : start ≤ i) (b : i < start+n) :
    oddPairCount i = oddPairCount (i+1) ↔ i ∈ haslerIndices := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases e : i = start+n
    · subst i
      rw [← eq_count _ (by omega),← eq_count _ (by omega)]
      exact h.1
    · exact ih (by omega) h.2 (by omega)
end Hasler
