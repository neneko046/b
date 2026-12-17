module

public import CastleNim.Rules
public import CombinatorialGames.Game.Graph
public import CombinatorialGames.Game.Impartial.Grundy

/-!
# Castle Nim game graphs

Well-founded move graphs and impartial game constructors.
-/

@[expose] public section

namespace CastleNim

def infiniteCastleGraph (k : ℕ) : GameGraph (ℕ × ℕ) where
  moves _ p := {p' | IsMove k p p'}

instance (k : ℕ) : (infiniteCastleGraph k).WellFounded where
  wf := Subrelation.wf
    (fun ⟨_, h⟩ => IsMove.sum_lt k _ _ h)
    (measure fun p : ℕ × ℕ => p.1 + p.2).wf

noncomputable def infiniteCastleGame (k : ℕ) (p : ℕ × ℕ) : IGame.{0} :=
  (infiniteCastleGraph k).toIGame p

instance (k : ℕ) (p : ℕ × ℕ) : IGame.Impartial (infiniteCastleGame k p) :=
  (infiniteCastleGraph k).impartial_toIGame rfl p

def finiteCastleGraph (k N : ℕ) : GameGraph (Fin N × Fin N) where
  moves _ p := {p' | IsMove k (p.1.val, p.2.val) (p'.1.val, p'.2.val)}

instance (k N : ℕ) : (finiteCastleGraph k N).WellFounded where
  wf := Subrelation.wf
    (fun ⟨_, h⟩ => IsMove.sum_lt k _ _ h)
    (measure fun p : Fin N × Fin N => p.1.val + p.2.val).wf

noncomputable def finiteCastleGame (k : ℕ) {N : ℕ} (p : Fin N × Fin N) : IGame.{0} :=
  (finiteCastleGraph k N).toIGame p

instance (k : ℕ) {N : ℕ} (p : Fin N × Fin N) : IGame.Impartial (finiteCastleGame k p) :=
  (finiteCastleGraph k N).impartial_toIGame rfl p

end CastleNim
