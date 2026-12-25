module

public import ChaosF.Section9.Proofs.LngCShellAssemble

/-! # Enlarging an actual-path tube to cover reference hits -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest)
open S9 Set

noncomputable def lngC_resize (V B : ℝ) (τ : VisitTest) : VisitTest :=
  { τ with U := V, B := B }

theorem lngC_target_enlarge {N : ℕ} (P Q : Pm) (D : Block N) (τ : VisitTest)
    (U B V R : ℝ) (hv : Q.Lv N * U + U ≤ P.Lv N * V) (hb : τ.B + R ≤ B)
    (i : Fin N) (u : ℝ) (hit : lngC_ShellTubeHit Q D U i τ u)
    (hx : ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ R)
    (he : ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ U) :
    Hits P D (lngC_resize V B τ) u i := by
  obtain ⟨ht, hpos, hvel⟩ := hit
  refine ⟨ht, ?_, ?_⟩
  · exact (norm_sub_le_norm_sub_add_norm_sub (τ.path u).1 (D.γ u i).1 (D.bar u i).1).trans
      ((add_le_add hpos hx).trans hb)
  · exact (norm_sub_le_norm_sub_add_norm_sub (τ.path u).2 (D.γ u i).2 (D.bar u i).2).trans
      ((add_le_add hvel he).trans hv)

theorem lngC_target_lok {N : ℕ} (hN : 2 ≤ N) (P Q : Pm) (D : Block N)
    (τ : VisitTest) (z U V B : ℝ) (m₁ : ℕ)
    (hτ : lngC_ShellTubeOk (N := N) Q z U m₁ τ)
    (hm : m₁ ≤ P.m) (hV : 0 < V) (hL : lngC_slabLen N z U ≤ V)
    (hB : B ≤ lngC_slabLen N z U * V)
    (hpoly : ∀ x ∈ ({B, V} : Set ℝ), (N : ℝ) ^ (-(P.m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ P.m) :
    LOk P D (lngC_resize V B τ) := by
  obtain ⟨⟨ζ, hζ, hpath⟩, hstart, hend, hlen, _, _⟩ := hτ
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  refine ⟨⟨ζ, hζ.trans (pow_le_pow_right₀ hn hm), Or.inr ⟨hpath, ?_⟩⟩,
    ⟨hstart, hend⟩, ?_, hpoly⟩
  · change B ≤ V ^ 2
    rw [pow_two]
    exact hB.trans (mul_le_mul_of_nonneg_right hL hV.le)
  · change B / V ≤ τ.len
    rw [hlen]
    exact (div_le_iff₀ hV).mpr hB

end ChaosF.Proofs
