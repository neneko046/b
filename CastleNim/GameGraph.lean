import CastleNim.Rules
import CombinatorialGames.Game.Graph
import CombinatorialGames.Game.Impartial.Grundy

/-!
# Castle Nim game graphs

Well-founded move graphs and impartial game constructors.
-/

namespace CastleNim

def infiniteCastleGraph (k : Nat) : GameGraph (Nat × Nat) where
  moves _ p := {p' | IsMove k p p'}

instance (k : Nat) : (infiniteCastleGraph k).WellFounded where
  wf := Subrelation.wf
    (fun ⟨_, h⟩ => IsMove.sum_lt k _ _ h)
    (measure fun p : Nat × Nat => p.1 + p.2).wf

noncomputable def infiniteCastleGame (k : Nat) (p : Nat × Nat) : IGame.{0} :=
  (infiniteCastleGraph k).toIGame p

instance (k : Nat) (p : Nat × Nat) : IGame.Impartial (infiniteCastleGame k p) :=
  (infiniteCastleGraph k).impartial_toIGame rfl p

def finiteCastleGraph (k N : Nat) : GameGraph (Fin N × Fin N) where
  moves _ p := {p' | IsMove k (p.1.val, p.2.val) (p'.1.val, p'.2.val)}

instance (k N : Nat) : (finiteCastleGraph k N).WellFounded where
  wf := Subrelation.wf
    (fun ⟨_, h⟩ => IsMove.sum_lt k _ _ h)
    (measure fun p : Fin N × Fin N => p.1.val + p.2.val).wf

noncomputable def finiteCastleGame (k : Nat) {N : Nat} (p : Fin N × Fin N) : IGame.{0} :=
  (finiteCastleGraph k N).toIGame p

instance (k : Nat) {N : Nat} (p : Fin N × Fin N) : IGame.Impartial (finiteCastleGame k p) :=
  (finiteCastleGraph k N).impartial_toIGame rfl p

end CastleNim
