import Target
import Mathlib
namespace Hasler
def mask : ℕ := 91496791606606572226282557166954975756124580103405213386480506066706684552407713005393110955391028432223122864787923833003524464155753295094028840049222348671323655872615099737955105964252451738993673157960343160823051855288561068800541814411025816101152977094657818340007976890045296756342213469002424229455292580000701522241184435415583175693957714515593111692377989671192113196370604211661653979718025913159283691190871333385491585824925294392123226100374890678836790597785025351020761342248593157174901974463336510421120273415538353843742087636302495241515390571846020896410629086776390045782647661957706024062254161878577228589309549854197591211048296815758992116997103297422162089550119585409163560972373404067986929039157916627097798479393264835123833635270069582392632804111774228611819021367062317362073933956998785469012162498271306638759439312791789930542527714821892594421092534128250091031095729887153026956447866561093293834860370358941388965128978742191074121014229305484081641662480630275379291397241966393248284557777198424919281166805277671659537982273571451762926873282649704106960037799413469131187198474430760981759154835042498873371014291211645484229315215934236840
def ps : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973]

def trial (i : ℕ) : Bool := decide (3 ≤ i) &&
  (List.range 63).all fun q => decide (2 ≤ q → q*q ≤ i → ¬ q ∣ i)

lemma spec (i : ℕ) (h : i ≤ 3946) :
    trial i = true ↔ 3 ≤ i ∧ i.Prime := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Nat.prime_def_le_sqrt, Nat.le_sqrt]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,by omega,?_⟩
    intro q l u
    exact b q (by nlinarith) l u
  · rintro ⟨a,_,b⟩
    exact ⟨a,fun q _ => b q⟩

lemma ascending : ps.Pairwise (· < ·) := by decide +kernel
lemma low : ∀ i ∈ ps, 3 ≤ i := by decide +kernel
lemma region0 : ∀ i : Fin 160, mask.testBit (0+i.val) = trial (0+i.val) := by decide +kernel
lemma region160 : ∀ i : Fin 160, mask.testBit (160+i.val) = trial (160+i.val) := by decide +kernel
lemma region320 : ∀ i : Fin 160, mask.testBit (320+i.val) = trial (320+i.val) := by decide +kernel
lemma region480 : ∀ i : Fin 160, mask.testBit (480+i.val) = trial (480+i.val) := by decide +kernel
lemma region640 : ∀ i : Fin 160, mask.testBit (640+i.val) = trial (640+i.val) := by decide +kernel
lemma region800 : ∀ i : Fin 160, mask.testBit (800+i.val) = trial (800+i.val) := by decide +kernel
lemma region960 : ∀ i : Fin 160, mask.testBit (960+i.val) = trial (960+i.val) := by decide +kernel
lemma region1120 : ∀ i : Fin 160, mask.testBit (1120+i.val) = trial (1120+i.val) := by decide +kernel
lemma region1280 : ∀ i : Fin 160, mask.testBit (1280+i.val) = trial (1280+i.val) := by decide +kernel
lemma region1440 : ∀ i : Fin 160, mask.testBit (1440+i.val) = trial (1440+i.val) := by decide +kernel
lemma region1600 : ∀ i : Fin 160, mask.testBit (1600+i.val) = trial (1600+i.val) := by decide +kernel
lemma region1760 : ∀ i : Fin 160, mask.testBit (1760+i.val) = trial (1760+i.val) := by decide +kernel
lemma region1920 : ∀ i : Fin 160, mask.testBit (1920+i.val) = trial (1920+i.val) := by decide +kernel
lemma region2080 : ∀ i : Fin 160, mask.testBit (2080+i.val) = trial (2080+i.val) := by decide +kernel
lemma region2240 : ∀ i : Fin 160, mask.testBit (2240+i.val) = trial (2240+i.val) := by decide +kernel
lemma region2400 : ∀ i : Fin 160, mask.testBit (2400+i.val) = trial (2400+i.val) := by decide +kernel
lemma region2560 : ∀ i : Fin 160, mask.testBit (2560+i.val) = trial (2560+i.val) := by decide +kernel
lemma region2720 : ∀ i : Fin 160, mask.testBit (2720+i.val) = trial (2720+i.val) := by decide +kernel
lemma region2880 : ∀ i : Fin 160, mask.testBit (2880+i.val) = trial (2880+i.val) := by decide +kernel
lemma region3040 : ∀ i : Fin 160, mask.testBit (3040+i.val) = trial (3040+i.val) := by decide +kernel
lemma region3200 : ∀ i : Fin 160, mask.testBit (3200+i.val) = trial (3200+i.val) := by decide +kernel
lemma region3360 : ∀ i : Fin 160, mask.testBit (3360+i.val) = trial (3360+i.val) := by decide +kernel
lemma region3520 : ∀ i : Fin 160, mask.testBit (3520+i.val) = trial (3520+i.val) := by decide +kernel
lemma region3680 : ∀ i : Fin 160, mask.testBit (3680+i.val) = trial (3680+i.val) := by decide +kernel
lemma region3840 : ∀ i : Fin 107, mask.testBit (3840+i.val) = trial (3840+i.val) := by decide +kernel
lemma primeBits (i : ℕ) (h : i ≤ 3946) : mask.testBit i = true ↔ 3 ≤ i ∧ i.Prime := by
  rw [← spec i h]
  suffices e : mask.testBit i = trial i by rw [e]
  by_cases a0 : i < 160
  · have u := region0 ⟨i-0,by omega⟩
    change mask.testBit (0+(i-0)) = trial (0+(i-0)) at u
    rwa [show 0+(i-0) = i by omega] at u
  by_cases a160 : i < 320
  · have u := region160 ⟨i-160,by omega⟩
    change mask.testBit (160+(i-160)) = trial (160+(i-160)) at u
    rwa [show 160+(i-160) = i by omega] at u
  by_cases a320 : i < 480
  · have u := region320 ⟨i-320,by omega⟩
    change mask.testBit (320+(i-320)) = trial (320+(i-320)) at u
    rwa [show 320+(i-320) = i by omega] at u
  by_cases a480 : i < 640
  · have u := region480 ⟨i-480,by omega⟩
    change mask.testBit (480+(i-480)) = trial (480+(i-480)) at u
    rwa [show 480+(i-480) = i by omega] at u
  by_cases a640 : i < 800
  · have u := region640 ⟨i-640,by omega⟩
    change mask.testBit (640+(i-640)) = trial (640+(i-640)) at u
    rwa [show 640+(i-640) = i by omega] at u
  by_cases a800 : i < 960
  · have u := region800 ⟨i-800,by omega⟩
    change mask.testBit (800+(i-800)) = trial (800+(i-800)) at u
    rwa [show 800+(i-800) = i by omega] at u
  by_cases a960 : i < 1120
  · have u := region960 ⟨i-960,by omega⟩
    change mask.testBit (960+(i-960)) = trial (960+(i-960)) at u
    rwa [show 960+(i-960) = i by omega] at u
  by_cases a1120 : i < 1280
  · have u := region1120 ⟨i-1120,by omega⟩
    change mask.testBit (1120+(i-1120)) = trial (1120+(i-1120)) at u
    rwa [show 1120+(i-1120) = i by omega] at u
  by_cases a1280 : i < 1440
  · have u := region1280 ⟨i-1280,by omega⟩
    change mask.testBit (1280+(i-1280)) = trial (1280+(i-1280)) at u
    rwa [show 1280+(i-1280) = i by omega] at u
  by_cases a1440 : i < 1600
  · have u := region1440 ⟨i-1440,by omega⟩
    change mask.testBit (1440+(i-1440)) = trial (1440+(i-1440)) at u
    rwa [show 1440+(i-1440) = i by omega] at u
  by_cases a1600 : i < 1760
  · have u := region1600 ⟨i-1600,by omega⟩
    change mask.testBit (1600+(i-1600)) = trial (1600+(i-1600)) at u
    rwa [show 1600+(i-1600) = i by omega] at u
  by_cases a1760 : i < 1920
  · have u := region1760 ⟨i-1760,by omega⟩
    change mask.testBit (1760+(i-1760)) = trial (1760+(i-1760)) at u
    rwa [show 1760+(i-1760) = i by omega] at u
  by_cases a1920 : i < 2080
  · have u := region1920 ⟨i-1920,by omega⟩
    change mask.testBit (1920+(i-1920)) = trial (1920+(i-1920)) at u
    rwa [show 1920+(i-1920) = i by omega] at u
  by_cases a2080 : i < 2240
  · have u := region2080 ⟨i-2080,by omega⟩
    change mask.testBit (2080+(i-2080)) = trial (2080+(i-2080)) at u
    rwa [show 2080+(i-2080) = i by omega] at u
  by_cases a2240 : i < 2400
  · have u := region2240 ⟨i-2240,by omega⟩
    change mask.testBit (2240+(i-2240)) = trial (2240+(i-2240)) at u
    rwa [show 2240+(i-2240) = i by omega] at u
  by_cases a2400 : i < 2560
  · have u := region2400 ⟨i-2400,by omega⟩
    change mask.testBit (2400+(i-2400)) = trial (2400+(i-2400)) at u
    rwa [show 2400+(i-2400) = i by omega] at u
  by_cases a2560 : i < 2720
  · have u := region2560 ⟨i-2560,by omega⟩
    change mask.testBit (2560+(i-2560)) = trial (2560+(i-2560)) at u
    rwa [show 2560+(i-2560) = i by omega] at u
  by_cases a2720 : i < 2880
  · have u := region2720 ⟨i-2720,by omega⟩
    change mask.testBit (2720+(i-2720)) = trial (2720+(i-2720)) at u
    rwa [show 2720+(i-2720) = i by omega] at u
  by_cases a2880 : i < 3040
  · have u := region2880 ⟨i-2880,by omega⟩
    change mask.testBit (2880+(i-2880)) = trial (2880+(i-2880)) at u
    rwa [show 2880+(i-2880) = i by omega] at u
  by_cases a3040 : i < 3200
  · have u := region3040 ⟨i-3040,by omega⟩
    change mask.testBit (3040+(i-3040)) = trial (3040+(i-3040)) at u
    rwa [show 3040+(i-3040) = i by omega] at u
  by_cases a3200 : i < 3360
  · have u := region3200 ⟨i-3200,by omega⟩
    change mask.testBit (3200+(i-3200)) = trial (3200+(i-3200)) at u
    rwa [show 3200+(i-3200) = i by omega] at u
  by_cases a3360 : i < 3520
  · have u := region3360 ⟨i-3360,by omega⟩
    change mask.testBit (3360+(i-3360)) = trial (3360+(i-3360)) at u
    rwa [show 3360+(i-3360) = i by omega] at u
  by_cases a3520 : i < 3680
  · have u := region3520 ⟨i-3520,by omega⟩
    change mask.testBit (3520+(i-3520)) = trial (3520+(i-3520)) at u
    rwa [show 3520+(i-3520) = i by omega] at u
  by_cases a3680 : i < 3840
  · have u := region3680 ⟨i-3680,by omega⟩
    change mask.testBit (3680+(i-3680)) = trial (3680+(i-3680)) at u
    rwa [show 3680+(i-3680) = i by omega] at u
  by_cases a3840 : i < 3947
  · have u := region3840 ⟨i-3840,by omega⟩
    change mask.testBit (3840+(i-3840)) = trial (3840+(i-3840)) at u
    rwa [show 3840+(i-3840) = i by omega] at u
  omega
end Hasler
