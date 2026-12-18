module

public import CastleNim.Mex.Basic
public import CombinatorialGames.Game.Graph
public import CombinatorialGames.Game.Impartial.Grundy

/-!
# Grundy transfer

Transfer mex certificates on well-founded game graphs to Grundy nimbers.
-/

public section

namespace CastleNim

theorem grundyAux_eq_of_isMex {α : Type} (graph : GameGraph α) [graph.WellFounded]
    (value : α → ℕ)
    (hc : ∀ p,
      IsMex (fun p' => p' ∈ graph.moves Player.right p) value (value p))
    (p : α) :
    (graph.toIGame p : IGame.{0}).grundyAux Player.right = Nimber.of (value p) := by
  induction p using (GameGraph.WellFounded.wf graph).induction with
  | h p ih =>
    obtain ⟨hno, hwit⟩ := isMex_iff.mp (hc p)
    apply le_antisymm
    · apply IGame.grundyAux_le_of_notMem
      rw [graph.moves_toIGame]
      rintro ⟨_, ⟨p', hp', rfl⟩, heq⟩
      rw [ih p' ⟨Player.right, hp'⟩] at heq
      apply hno p' hp'
      exact Nat.cast_injective (Nimber.of.injective heq)
    · apply IGame.le_grundyAux_iff.mpr
      intro o ho
      have ho' : o < Nimber.of (value p) := ho
      obtain ⟨m, rfl⟩ := Nimber.eq_natCast_of_le_natCast ho'.le
      have hm : m < value p := Nat.cast_lt.mp (Nimber.of.lt_iff_lt.mp ho')
      obtain ⟨p', hp', heq⟩ := hwit m hm
      rw [graph.moves_toIGame]
      exact ⟨graph.toIGame p', ⟨p', hp', rfl⟩, by rw [ih p' ⟨Player.right, hp'⟩, heq]⟩

end CastleNim
