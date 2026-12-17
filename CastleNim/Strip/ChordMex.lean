module

public import CastleNim.Strip.Chord
public import CastleNim.Strip.RayMex
public import CastleNim.Strip.ChordExclusion
public import CastleNim.Strip.ChordCoverage

/-!
# Chord Mex

Transfer of ordered endpoint certificates to ray mex certificates.
-/

@[expose] public section

namespace CastleNim.Strip.Chord
open CastleNim
open CastleNim.Strip
open CastleNim.Strip.Stationary

theorem chordMexAt_of_ordered (k q a b : ℤ) (hv : IsValidChord k a b) (hno : NoHit k q)
    (hwit : ∀ m, 0 ≤ m → m < orderedChordOffset k q a b → HitsChordOffset k q a b m) :
    ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k b (b - a) := by
  have hvalid := hv
  unfold IsValidChord at hvalid
  unfold ChordMexAt
  rw [show b - (b - a) = a by omega, chordOffset_comm k q b a,
    chordOffset_eq_orderedChordOffset k q a b (by omega) (by omega) (by omega)]
  have hmex : OffsetMex (orderedChordOffset k q a b) (HitsChordOffset k q a b) :=
    ⟨fun ⟨a', b', hm, he⟩ => hno a b a' b' hv hm he, hwit⟩
  apply OffsetMex.transport _ hmex
  intro m _
  simp only [HitsOffset, HitsChordOffset]
  constructor
  case' mp =>
    rintro (⟨j, hj, hjd, he⟩ | ⟨j, hj, hjk, he⟩)
    case' inl => by_cases ha0 : a = 0
    case' inr => by_cases h : j < b
  case' mpr =>
    rintro ⟨a', b', he, heq⟩
    unfold IsChordMove at he
    rcases he with
      ⟨ha0, ha', hb', hb'hi⟩ | ⟨ha0, ha', ha'hi, hb'⟩ | ⟨ha', ha'hi, hb'⟩ | ⟨ha', hb', hb'hi⟩
    case' inl => refine Or.inl ⟨b' - a + 1, by omega, by omega, ?_⟩
    case' inr.inl => refine Or.inl ⟨a' + 1, by omega, by omega, ?_⟩
    case' inr.inr.inl => refine Or.inr ⟨b - 1 - a', by omega, by omega, ?_⟩
    case' inr.inr.inr => refine Or.inr ⟨b - 1 - b' + (k + 2), by omega, by omega, ?_⟩
  all_goals
    simp (disch := omega) only [chordOffset, onRepresentatives, emod_centered, ite_eq_left,
      ite_eq_right, Int.min_eq_left, Int.min_eq_right, Int.max_eq_left, Int.max_eq_right] at *
    first
    | refine ⟨_, _, ?_, he⟩; unfold IsChordMove; omega
    | rw [← heq]; congr 1 <;> omega

private theorem chordMexAt_of_swap (k q t d : ℤ) :
    ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k (t - d) (k + 2 - d) →
    ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k t d := by
  have hperiod (x : ℤ) : (x - (k + 2)) % (k + 2) = x % (k + 2) := by
    rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
  have he₁ : t - d - (k + 2 - d) = t - (k + 2) := by omega
  have he₂ : t - (k + 2) - 1 = t - 1 - (k + 2) := by omega
  have he₃ (j : ℤ) : t - 1 - (k + 2) + j = t - 1 - (k + 2 - j) := by omega
  have he₄ (j : ℤ) : t - d - 1 - j = (t - d - 1 + (k + 2 - j)) - (k + 2) := by omega
  simp only [ChordMexAt, chordOffset, onRepresentatives,
    he₁, he₂, he₃, he₄, hperiod, Int.min_comm, Int.max_comm]
  intro hm
  apply OffsetMex.transport _ hm
  intro m _
  exact (hitsOffset_reverse k d m _ _).symm

theorem chordMexAt_of_noHit_of_witness
    (k q t d : ℤ) (hk : 5 ≤ k) (hd : 2 ≤ d) (hdk : d ≤ k)
    (hno : NoHit k q)
    (hwit : ∀ a b m, IsValidChord k a b →
      0 ≤ m → m < orderedChordOffset k q a b →
      HitsChordOffset k q a b m) :
    ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k t d := by
  apply (chordMexAt_emod_iff _ _ k t d).mpr
  let t' := t % (k + 2)
  have ht'0 : 0 ≤ t' := Int.emod_nonneg _ (by omega)
  have ht'1 : t' < k + 2 := Int.emod_lt_of_pos _ (by omega)
  change ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k t' d
  have hordered (a b : ℤ) (hv : IsValidChord k a b) :
      ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k b (b - a) :=
    chordMexAt_of_ordered k q a b hv hno (fun m hm0 hmlt => hwit _ _ m hv hm0 hmlt)
  by_cases hdle : d ≤ t'
  · simpa only [show t' - (t' - d) = d by omega] using
      hordered (t' - d) t' (by unfold IsValidChord; omega)
  · apply chordMexAt_of_swap
    apply (chordMexAt_emod_iff _ _ k (t' - d) (k + 2 - d)).mpr
    rw [emod_negative (k + 2) (t' - d) (by omega) (by omega)]
    change ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k
      (t' - d + (k + 2)) (k + 2 - d)
    simpa only [show t' - d + (k + 2) - t' = k + 2 - d by omega] using
      hordered t' (t' - d + (k + 2)) (by unfold IsValidChord; omega)

-- One layer-to-layer mex theorem covers all transitions.
theorem chordMexAt_chordOffset (k q t d : ℤ) (hk : 5 ≤ k) (hq : 3 ≤ q)
    (hd : 2 ≤ d) (hdk : d ≤ k) :
    ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k t d := by
  exact chordMexAt_of_noHit_of_witness k q t d hk hd hdk (Direct.noHit k q hq)
    (fun a b m hv hm hlt => hitsChordOffset_of_lt k q a b m hk hq hv hm hlt)

end CastleNim.Strip.Chord
