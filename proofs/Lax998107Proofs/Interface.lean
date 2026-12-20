import Lax998107.Setup
import Lax998107Proofs.PolyFramework

/-! Translate the public predicates to the bundled forms used in the proof. -/
namespace Lax998107Proofs.Interface
open Lax998107 Equiv

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W k : ℕ}

theorem frame_iff : Setup.Frame S ↔ Hexagon.Induct.Frame S := by
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,d,e⟩
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,d,e⟩

theorem prepared_iff : Setup.Prepared S ↔ Hexagon.Ready S := by
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨a,b,c,d,e,f⟩
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨a,b,c,d,e,f⟩

theorem ready_iff : Setup.Ready S W k ↔ Sixteen.Ready S W k := by
  constructor
  · rintro ⟨p,hp,hs,hi,ha⟩
    exact ⟨⟨p,hp.1,hp.2⟩,hs,hi,ha⟩
  · rintro ⟨q,hs,hi,ha⟩
    exact ⟨q.w,⟨q.nonneg,q.total⟩,hs,hi,ha⟩

theorem precise_iff {p : Law.Prob V} :
    Setup.Precise p.w k ↔ PolyDiam.Precise p k := Iff.rfl

theorem supported_iff {p : Law.Prob V} :
    Setup.Supported p.w S W ↔ p.Supported S W := Iff.rfl

end Lax998107Proofs.Interface
