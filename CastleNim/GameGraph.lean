module

public import CastleNim.Rules
public import CombinatorialGames.Game.Graph
public import CombinatorialGames.Game.Impartial.Grundy

/-!
# Castle Nim game graphs

Well-founded move graphs and impartial game constructors.
The graph and game constructors retain the reduction behavior of the challenge specification.
-/

public section

namespace CastleNim

@[expose] def infiniteCastleGraph (k : ℕ) : GameGraph (ℕ × ℕ) where
  moves _ p := {p' | IsMove k p p'}

/-- Every infinite-board move decreases the coordinate sum. -/
theorem infiniteCastleGraph_wf (k : ℕ) :
    WellFounded (fun a b : ℕ × ℕ => ∃ p, a ∈ (infiniteCastleGraph k).moves p b) :=
  Subrelation.wf
    (fun h => Exists.elim h (fun _ hp => IsMove.sum_lt k _ _ hp))
    (measure fun p : ℕ × ℕ => p.1 + p.2).wf

instance (k : ℕ) : (infiniteCastleGraph k).WellFounded where
  wf := infiniteCastleGraph_wf k

@[expose] noncomputable def infiniteCastleGame (k : ℕ) (p : ℕ × ℕ) : IGame.{0} :=
  (infiniteCastleGraph k).toIGame p

instance (k : ℕ) (p : ℕ × ℕ) : IGame.Impartial (infiniteCastleGame k p) :=
  (infiniteCastleGraph k).impartial_toIGame rfl p

@[expose] def finiteCastleGraph (k N : ℕ) : GameGraph (Fin N × Fin N) where
  moves _ p := {p' | IsMove k (p.1.val, p.2.val) (p'.1.val, p'.2.val)}

/-- Every finite-board move decreases the coordinate sum. -/
theorem finiteCastleGraph_wf (k N : ℕ) :
    WellFounded (fun a b : Fin N × Fin N => ∃ p, a ∈ (finiteCastleGraph k N).moves p b) :=
  Subrelation.wf
    (fun h => Exists.elim h (fun _ hp => IsMove.sum_lt k _ _ hp))
    (measure fun p : Fin N × Fin N => p.1.val + p.2.val).wf

instance (k N : ℕ) : (finiteCastleGraph k N).WellFounded where
  wf := finiteCastleGraph_wf k N

@[expose] noncomputable def finiteCastleGame (k : ℕ) {N : ℕ} (p : Fin N × Fin N) : IGame.{0} :=
  (finiteCastleGraph k N).toIGame p

instance (k : ℕ) {N : ℕ} (p : Fin N × Fin N) : IGame.Impartial (finiteCastleGame k p) :=
  (finiteCastleGraph k N).impartial_toIGame rfl p

end CastleNim
