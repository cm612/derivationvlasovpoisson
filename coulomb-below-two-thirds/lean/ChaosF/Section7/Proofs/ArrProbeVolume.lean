module

public import ChaosF.Section7.Proofs.ArrProbeGlue
public import ChaosF.Section6.Proofs.ProbeCondition

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6
open scoped ENNReal

/-- Relabeling finitely many offset coordinates preserves volume on every set. -/
theorem arr_probe_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (A : Set (ι' → Pos)) :
    volume ((MeasurableEquiv.piCongrLeft (fun _ : ι' => Pos) e) ⁻¹' A) = volume A := by
  have hm := volume_measurePreserving_piCongrLeft (fun _ : ι' => Pos) e
  rw [← MeasurableEquiv.map_apply, hm.map_eq]

/-- The arbitrary-time probe bound when all first endpoints carry offsets. -/
theorem arr_probe_volume {F : Pred} {N k : ℕ} (s : ℝ) (Zh : Config N) (M : Fin k → Fin N × Fin N)
    (hM : IsMatching M) (j : Fin k ↪ Fin N) (hj : ∀ e, j e = (M e).1)
    (t r : Fin k → ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hsmall : 4 * scTau N + 2 * ((8748 * max 0 (Bs 1) + 364) / gz 1 N +
      6 * Cf * scTau N ^ 2) ≤ 1 / 4)
    (ht : ∀ e, t e ∈ Icc s F.θ) (hr : ∀ e, 0 ≤ r e) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (hprobe : ∀ (ξ : Fin N → Pos) (p : Fin k → Prop) [DecidablePred p],
      ∀ (u : {e // ¬p e} → Pos) (v : Fin k → Pos) (t' r' : {e // p e} → ℝ),
      (∀ e, t' e ∈ Icc s F.θ) → (∀ e, 0 ≤ r' e) →
      volume {x : {e // p e} → Pos | (∀ e, ‖x e‖ ≤ 1) ∧ ∀ e : {e // p e},
        ‖(F.dz s (shift Zh (glue M ξ (probeAssemble p x u v))) (M e).1 (M e).2 (t' e)).1‖ ≤ r' e} ≤
        ∏ e : {e // p e}, ENNReal.ofReal (4 * r' e / scRf N) ^ 3) :
    volume {x : Fin k → Pos | (∀ e, ‖x e‖ ≤ 1) ∧ ∀ e,
      ‖(F.dz s (Zh - arrShift (Finset.univ.image j) (scRf N) (Function.extend j x 0))
        (M e).1 (M e).2 (t e)).1‖ ≤ r e} ≤
      ∏ e, ENNReal.ofReal (4 * r e / scRf N) ^ 3 := by
  let ι := {e : Fin k // True}
  let e : Fin k ≃ ι := (Equiv.subtypeUnivEquiv (fun _ : Fin k => trivial)).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι => Pos) e
  let u : {e : Fin k // ¬True} → Pos := 0
  let A : Set (ι → Pos) := {x | (∀ a, ‖x a‖ ≤ 1) ∧ ∀ a : ι,
    ‖(F.dz s (shift Zh (glue M 0 (probeAssemble (fun _ => True) x u 0)))
      (M a).1 (M a).2 (t a)).1‖ ≤ r a}
  have hA : volume A ≤ ∏ a : ι, ENNReal.ofReal (4 * r a / scRf N) ^ 3 :=
    hprobe 0 (fun _ => True) u 0 (fun a => t a) (fun a => r a) (fun a => ht a) (fun a => hr a)
  have he (x : Fin k → Pos) (a : ι) : E x a = x a.val := by
    have ha : e a.val = a := Subtype.ext rfl
    rw [← ha]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => Pos) e x a.val
  have hsub : {x : Fin k → Pos | (∀ a, ‖x a‖ ≤ 1) ∧ ∀ a,
      ‖(F.dz s (Zh - arrShift (Finset.univ.image j) (scRf N) (Function.extend j x 0))
        (M a).1 (M a).2 (t a)).1‖ ≤ r a} ⊆ E ⁻¹' A := by
    rintro x ⟨hx, hv⟩
    have hassemble : probeAssemble (fun _ : Fin k => True) (E x) u 0 =
        fun a => (x a, 0) := by
      funext a
      unfold probeAssemble
      simp only [dite_true, he, Pi.zero_apply]
    have hglue := arr_probe_glue M hM j hj Zh x hx
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [he]
      exact hx a
    · rw [hassemble, ← hglue]
      exact hv a
  calc
    _ ≤ volume (E ⁻¹' A) := measure_mono hsub
    _ = volume A := arr_probe_reindex e A
    _ ≤ _ := hA
    _ = _ := e.symm.prod_comp (fun a => ENNReal.ofReal (4 * r a / scRf N) ^ 3)

end ChaosF.Proofs
