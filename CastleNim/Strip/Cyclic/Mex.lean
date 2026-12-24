module

public import CastleNim.Strip.Cyclic.Basic
public import CastleNim.Strip.RayMex
public import CastleNim.Strip.Cyclic.Transition

/-!
# Cyclic mex

Transfer of ordered endpoint certificates to ray mex certificates.
-/

public section

namespace CastleNim.Strip.Cyclic
open CastleNim
open CastleNim.Strip
open CastleNim.Strip.Stationary

/-- The two circular rays and the ordered move relation have the same label image,
    for any chart on ordered representatives. -/
theorem hitsOffset_iff_ordered (k a b m : ℤ) (g : ℤ → ℤ → ℤ) (hv : IsValidPair k a b) :
    Strip.HitsOffset k (b - a) (fun j => onRepresentatives k g (a - 1) (a - 1 + j))
      (fun j => onRepresentatives k g (b - 1) (b - 1 - j)) m ↔
      HitsOffset k a b g m := by
  simp only [isValidPair_iff] at hv
  rw [Strip.hitsOffset_iff, hitsOffset_iff]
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
    simp (disch := omega) only [onRepresentatives, emod_centered, ite_eq_left,
      ite_eq_right, Int.min_eq_left, Int.min_eq_right, Int.max_eq_left, Int.max_eq_right] at *
    first
    | refine ⟨_, _, ?_, he⟩; rw [Cyclic.isMove_iff]; omega
    | rw [← heq]; congr 1 <;> omega

theorem cyclicMexAt_iff_ordered (f g : ℤ → ℤ → ℤ) (k a b : ℤ) (hv : IsValidPair k a b) :
    CyclicMexAt (onRepresentatives k f) (onRepresentatives k g) k b (b - a) ↔
      OffsetMex (f a b) (HitsOffset k a b g) := by
  have hvalid := (isValidPair_iff k a b).mp hv
  have hval : onRepresentatives k f b a = f a b := by
    simp (disch := omega) only [onRepresentatives, Int.emod_eq_of_lt,
      Int.min_eq_right, Int.max_eq_left]
  simp only [cyclicMexAt_iff, show b - (b - a) = a by omega, hval,
    offsetMex_iff, hitsOffset_iff_ordered k a b _ g hv]

private theorem cyclicMexAt_swap_iff (f g : ℤ → ℤ → ℤ) (k t d : ℤ) :
    CyclicMexAt (onRepresentatives k f) (onRepresentatives k g) k (t - d) (k + 2 - d) ↔
    CyclicMexAt (onRepresentatives k f) (onRepresentatives k g) k t d := by
  have he₁ : t - d - (k + 2 - d) = t - (k + 2) := by omega
  have he₂ : t - (k + 2) - 1 = t - 1 - (k + 2) := by omega
  have he₃ (j : ℤ) : t - 1 - (k + 2) + j = t - 1 - (k + 2 - j) := by omega
  have he₄ (j : ℤ) : t - d - 1 - j = (t - d - 1 + (k + 2 - j)) - (k + 2) := by omega
  simp only [cyclicMexAt_iff, onRepresentatives,
    he₁, he₂, he₃, he₄, Int.sub_emod_right, Int.min_comm, Int.max_comm]
  symm
  exact iff_of_eq (congrArg (OffsetMex _) (funext fun m =>
    propext (hitsOffset_reverse_iff k d m _ _).symm))

/-- It suffices to certify the ordered pairs, for every periodic symmetric chart. -/
theorem cyclicMexAt_of_ordered (f g : ℤ → ℤ → ℤ) (k t d : ℤ) (hd : 2 ≤ d) (hdk : d ≤ k)
    (hordered : ∀ a b, IsValidPair k a b →
      CyclicMexAt (onRepresentatives k f) (onRepresentatives k g) k b (b - a)) :
    CyclicMexAt (onRepresentatives k f) (onRepresentatives k g) k t d := by
  apply (cyclicMexAt_emod_iff _ _ k t d).mpr
  let t' := t % (k + 2)
  have ht : 0 ≤ t' ∧ t' < k + 2 := remainder_bounds (k + 2) t (by omega)
  change CyclicMexAt (onRepresentatives k f) (onRepresentatives k g) k t' d
  by_cases hdle : d ≤ t'
  · simpa only [show t' - (t' - d) = d by omega] using
      hordered (t' - d) t' (by simp only [isValidPair_iff]; omega)
  · apply (cyclicMexAt_swap_iff _ _ k t' d).mp
    have hwrap : t' - d ≡ t' - d + (k + 2) [ZMOD k + 2] :=
      Int.add_modEq_right.symm
    apply (cyclicMexAt_modEq_iff _ _ k (k + 2 - d) hwrap).mpr
    simpa only [show t' - d + (k + 2) - t' = k + 2 - d by omega] using
      hordered t' (t' - d + (k + 2)) (by simp only [isValidPair_iff]; omega)

-- One layer-to-layer mex theorem covers all transitions.
theorem cyclicMexAt_offset (k q t d : ℤ) (hq : 3 ≤ q)
    (hd : 2 ≤ d) (hdk : d ≤ k) :
    CyclicMexAt (offset k q) (offset k (q - 1)) k t d := by
  apply cyclicMexAt_of_ordered _ _ k t d hd hdk
  intro a b hv
  rw [cyclicMexAt_iff_ordered _ _ k a b hv]
  exact OffsetMex.congr (fun m hle => hitsOffset_iff_of_le k q a b m hq hv hle)
    (offsetMex_iff.mpr ⟨by omega, fun m hlo hhi => ⟨hlo, hhi⟩⟩)

end CastleNim.Strip.Cyclic
