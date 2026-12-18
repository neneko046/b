module

public import CastleNim.Strip.Cyclic.Basic
public import CastleNim.Strip.RayMex
public import CastleNim.Strip.Cyclic.Exclusion
public import CastleNim.Strip.Cyclic.Coverage

/-!
# Cyclic mex

Transfer of ordered endpoint certificates to ray mex certificates.
-/

public section

namespace CastleNim.Strip.Cyclic
open CastleNim
open CastleNim.Strip
open CastleNim.Strip.Stationary

private theorem cyclicMexAt_of_ordered (k q a b : ℤ)
    (hv : IsValidPair k a b) (hno : NoEqualOffset k q)
    (hwit : ∀ m, 0 ≤ m → m < orderedOffset k q a b → HitsOffset k q a b m) :
    CyclicMexAt (offset k q) (offset k (q - 1)) k b (b - a) := by
  have hvalid := hv
  simp only [isValidPair_iff] at hvalid
  rw [cyclicMexAt_iff]
  rw [show b - (b - a) = a by omega, offset_comm k q b a,
    offset_eq_orderedOffset k q a b (by omega) (by omega) (by omega)]
  have hmex : OffsetMex (orderedOffset k q a b) (HitsOffset k q a b) := by
    apply offsetMex_iff.mpr
    refine ⟨?_, hwit⟩
    intro hhit
    obtain ⟨a', b', hm, he⟩ := (Cyclic.hitsOffset_iff k q a b _).mp hhit
    exact (noEqualOffset_iff k q).mp hno a b a' b' hv hm he
  apply OffsetMex.congr _ hmex
  intro m _
  simp only [CastleNim.Strip.hitsOffset_iff, Cyclic.hitsOffset_iff]
  constructor
  case' mp =>
    rintro (⟨j, hj, hjd, he⟩ | ⟨j, hj, hjk, he⟩)
    case' inl => by_cases ha0 : a = 0
    case' inr => by_cases h : j < b
  case' mpr =>
    rintro ⟨a', b', he, heq⟩
    rw [Cyclic.isMove_iff] at he
    rcases he with
      ⟨ha0, ha', hb', hb'hi⟩ | ⟨ha0, ha', ha'hi, hb'⟩ | ⟨ha', ha'hi, hb'⟩ | ⟨ha', hb', hb'hi⟩
    case' inl => refine Or.inl ⟨b' - a + 1, by omega, by omega, ?_⟩
    case' inr.inl => refine Or.inl ⟨a' + 1, by omega, by omega, ?_⟩
    case' inr.inr.inl => refine Or.inr ⟨b - 1 - a', by omega, by omega, ?_⟩
    case' inr.inr.inr => refine Or.inr ⟨b - 1 - b' + (k + 2), by omega, by omega, ?_⟩
  all_goals
    simp (disch := omega) only [offset, onRepresentatives, emod_centered, ite_eq_left,
      ite_eq_right, Int.min_eq_left, Int.min_eq_right, Int.max_eq_left, Int.max_eq_right] at *
    first
    | refine ⟨_, _, ?_, he⟩
      first
      | apply IsMove.of_fst <;> omega
      | apply IsMove.of_fst_wrap <;> omega
      | apply IsMove.of_snd <;> omega
      | apply IsMove.of_snd_swap <;> omega
    | rw [← heq]; congr 1 <;> omega

private theorem cyclicMexAt_of_swap (k q t d : ℤ) :
    CyclicMexAt (offset k q) (offset k (q - 1)) k (t - d) (k + 2 - d) →
    CyclicMexAt (offset k q) (offset k (q - 1)) k t d := by
  have hperiod (x : ℤ) : (x - (k + 2)) % (k + 2) = x % (k + 2) := by
    exact (Int.sub_modulus_modEq_iff.mpr (Int.ModEq.refl x)).eq
  have he₁ : t - d - (k + 2 - d) = t - (k + 2) := by omega
  have he₂ : t - (k + 2) - 1 = t - 1 - (k + 2) := by omega
  have he₃ (j : ℤ) : t - 1 - (k + 2) + j = t - 1 - (k + 2 - j) := by omega
  have he₄ (j : ℤ) : t - d - 1 - j = (t - d - 1 + (k + 2 - j)) - (k + 2) := by omega
  simp only [cyclicMexAt_iff, offset, onRepresentatives,
    he₁, he₂, he₃, he₄, hperiod, Int.min_comm, Int.max_comm]
  intro hm
  apply OffsetMex.congr _ hm
  intro m _
  exact (hitsOffset_reverse_iff k d m _ _).symm

private theorem cyclicMexAt_of_noEqualOffset_of_witness
    (k q t d : ℤ) (hk : 5 ≤ k) (hd : 2 ≤ d) (hdk : d ≤ k)
    (hno : NoEqualOffset k q)
    (hwit : ∀ a b m, IsValidPair k a b →
      0 ≤ m → m < orderedOffset k q a b →
      HitsOffset k q a b m) :
    CyclicMexAt (offset k q) (offset k (q - 1)) k t d := by
  apply (cyclicMexAt_emod_iff _ _ k t d).mpr
  let t' := t % (k + 2)
  have ht'0 : 0 ≤ t' := Int.emod_nonneg _ (by omega)
  have ht'1 : t' < k + 2 := Int.emod_lt_of_pos _ (by omega)
  change CyclicMexAt (offset k q) (offset k (q - 1)) k t' d
  have hordered (a b : ℤ) (hv : IsValidPair k a b) :
      CyclicMexAt (offset k q) (offset k (q - 1)) k b (b - a) :=
    cyclicMexAt_of_ordered k q a b hv hno (fun m hm0 hmlt => hwit _ _ m hv hm0 hmlt)
  by_cases hdle : d ≤ t'
  · simpa only [show t' - (t' - d) = d by omega] using
      hordered (t' - d) t' (by simp only [isValidPair_iff]; omega)
  · apply cyclicMexAt_of_swap
    have hwrap : t' - d ≡ t' - d + (k + 2) [ZMOD k + 2] :=
      Int.add_modEq_right.symm
    apply (cyclicMexAt_modEq_iff _ _ k (k + 2 - d) hwrap).mpr
    change CyclicMexAt (offset k q) (offset k (q - 1)) k
      (t' - d + (k + 2)) (k + 2 - d)
    simpa only [show t' - d + (k + 2) - t' = k + 2 - d by omega] using
      hordered t' (t' - d + (k + 2)) (by simp only [isValidPair_iff]; omega)

-- One layer-to-layer mex theorem covers all transitions.
theorem cyclicMexAt_offset (k q t d : ℤ) (hk : 5 ≤ k) (hq : 3 ≤ q)
    (hd : 2 ≤ d) (hdk : d ≤ k) :
    CyclicMexAt (offset k q) (offset k (q - 1)) k t d := by
  exact cyclicMexAt_of_noEqualOffset_of_witness k q t d hk hd hdk (noEqualOffset k q hq)
    (fun a b m hv hm hlt => hitsOffset_of_lt k q a b m hk hq hv hm hlt)

end CastleNim.Strip.Cyclic
