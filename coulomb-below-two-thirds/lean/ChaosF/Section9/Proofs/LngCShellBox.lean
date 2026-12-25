module

public import ChaosF.Section9.Proofs.LngCShellAssemble
public import ChaosF.Section9.Proofs.LngCBoxHit

/-! Construct the prescribed shell tests from straight paths and transported boxes. -/

@[expose] public section

namespace ChaosF.Proofs

open Set
open S3 (Block VisitTest sc eW)
open S9

/-- The straight path with the prescribed slab dimensions defines an admissible shell tube. -/
theorem lngC_shell_box {N : ℕ} (P : Pm) (D : Block N) (z U a : ℝ) (m₁ : ℕ)
    (ζ : Phase) (hζ : ‖ζ‖ ≤ (N : ℝ) ^ m₁) (ha : 0 ≤ a)
    (ht : a + lngC_slabLen N z U ≤ 3 * sc xT N) :
    ∃ τ : VisitTest, lngC_ShellTubeOk (N := N) P z U m₁ τ ∧ τ.start = a ∧
      τ.path = (fun u => (ζ.1 + u • ζ.2, ζ.2)) ∧
      ∀ i u, u ∈ Icc a (a + lngC_slabLen N z U) →
        ‖ζ.1 + u • ζ.2 - (D.γ u i).1‖ ≤ P.Lv N *
          (if logScale N ^ 4 * sc eW N ≤ U then sc (xT - 4 * z / 3 + eW) N
            else sc (xT - z) N * U / max 1 U) →
        ‖ζ.2 - (D.γ u i).2‖ ≤ P.Lv N * U → lngC_ShellTubeHit P D U i τ u := by
  let τ : VisitTest := ⟨fun u => (ζ.1 + u • ζ.2, ζ.2), a, lngC_slabLen N z U,
    P.Lv N * lngC_width N z U, U⟩
  refine ⟨τ, ⟨⟨ζ, hζ, rfl⟩, ha, ht, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
  intro i u hu hp hv
  exact ⟨hu, hp, hv⟩

/-- The transported source box, together with a shell contact and a velocity error bound,
places the actual target in the shell tube at the contact time. -/
theorem lngC_shell_box_contact {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N)
    (z U a : ℝ) (m₁ : ℕ) (hm₁ : 7 ≤ m₁) (x v : Pos)
    (hx : ‖x‖ ≤ (N : ℝ) ^ 6) (hv : ‖v‖ ≤ (N : ℝ) ^ 6) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (ht : a + lngC_slabLen N z U ≤ 3 * sc xT N) (hU : 0 < U) (hLv : 8 ≤ P.Lv N)
    (hcut : sc xb N ≤ lngC_width N z U) :
    ∃ τ : VisitTest, lngC_ShellTubeOk (N := N) P z U m₁ τ ∧ τ.start = a ∧
      τ.path = (fun u => (x + (u - a) • v, v)) ∧
      ∀ i l u, u ∈ Icc a (a + lngC_slabLen N z U) → lngC_ShellContact D U u l i →
        ‖(D.γ u l).1 - (x + (u - a) • v)‖ ≤ lngC_width N z U →
        ‖(D.γ u l).2 - v‖ ≤ U → ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ U →
        lngC_ShellTubeHit P D U i τ u := by
  let ζ : Phase := (x - a • v, v)
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hζ : ‖ζ‖ ≤ (N : ℝ) ^ m₁ :=
    (lngC_box_launch_norm hN ha ha₁ x v hx hv).trans (pow_le_pow_right₀ hN₁ hm₁)
  have hflight (u : ℝ) : ζ.1 + u • ζ.2 = x + (u - a) • v := by
    dsimp only [ζ]
    rw [sub_smul]
    abel
  obtain ⟨τ, hok, hstart, hpath, hhit⟩ := lngC_shell_box P D z U a m₁ ζ hζ ha ht
  refine ⟨τ, hok, hstart, ?_, ?_⟩
  · rw [hpath]
    funext u
    rw [hflight]
  · intro i l u hu hcontact hpos hvel htrack
    have hB : 0 ≤ lngC_width N z U := ((lp_sc_pos (by exact_mod_cast hN) xb).le).trans hcut
    have h := lngC_box_hit (lngC_slabLen_pos hN z U).le hB hU hLv hu ζ
      (D.γ u l) (D.γ u i) (D.bar u i) (by rwa [hflight]) hvel
      (hcontact.1.trans hcut) hcontact.2.2 htrack
    exact hhit i u hu h.1 h.2

end ChaosF.Proofs
