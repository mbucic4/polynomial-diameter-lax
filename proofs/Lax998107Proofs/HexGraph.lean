import Lax998107Proofs.DiameterBatch029
import Lax998107Proofs.DiameterBatch027

namespace Lax998107Proofs

/-! # Graph and word forms of the improved bound -/
namespace Hexagon
open Real Diameter WordBall Equiv
open scoped Pointwise

def GraphBound : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ exp (C * log n * log (2 + log (log n)))

def WordBound : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ S : Finset (Perm (Fin n)),
        Subgroup.closure (S : Set (Perm (Fin n))) = alternatingGroup (Fin n) →
      ∀ g ∈ alternatingGroup (Fin n), ∃ w : List (Perm (Fin n)),
        (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
        (w.length:ℝ) ≤ exp (C * log n * log (2 + log (log n))) ∧ w.prod = g

theorem words (h : AlternatingBound) : WordBound := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C,hC,fun n hn S hS g hg => ?_⟩
  have hh := H (by simpa using hn) S hS g hg
  rw [Fintype.card_fin] at hh
  obtain ⟨w,hw,hl,hg'⟩ := WordBall.mem_ball.mp hh
  refine ⟨w,?_,(Nat.cast_le.mpr hl).trans (Nat.floor_le (exp_pos _).le),hg'⟩
  intro a ha
  rcases Finset.mem_union.mp (hw _ ha) with h|h
  · exact Or.inl h
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_inv.mp h
    exact Or.inr (by simpa only [inv_inv] using hx)

theorem graph (h : AlternatingBound) : GraphBound := by
  classical
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C,hC,?_⟩
  intro n hn S hS
  let T := S.toFinset.image (alternatingGroup (Fin n)).subtype
  have hT : Subgroup.closure (T : Set (Perm (Fin n))) = alternatingGroup (Fin n) := by
    unfold T
    rw [Finset.coe_image,← MonoidHom.map_closure,Set.coe_toFinset,hS,
      ← MonoidHom.range_eq_map,Subgroup.range_subtype]
  have he : cayleyGraph T = SimpleGraph.mulCayley S := by
    unfold cayleyGraph
    congr 1
    ext g
    change g.val ∈ T ↔ g ∈ S
    unfold T
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a,ha,he⟩
      exact (show a = g from Subtype.ext he) ▸ Set.mem_toFinset.mp ha
    · exact fun h => ⟨g,Set.mem_toFinset.mpr h,rfl⟩
  have hh := H (by simpa using hn) T hT
  rw [Fintype.card_fin] at hh
  obtain ⟨hc,hd⟩ := cayleyGraph_connected_diam_le hT hh
  rw [← he]
  exact ⟨hc,(Nat.cast_le.mpr hd).trans (Nat.floor_le (exp_pos _).le)⟩

end Hexagon
