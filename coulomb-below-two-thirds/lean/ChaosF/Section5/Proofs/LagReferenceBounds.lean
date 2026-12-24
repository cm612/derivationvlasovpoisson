module
public import ChaosF.Section5.Proofs.LagReference

@[expose] public section
namespace ChaosF.Proofs
open Set CoulombCutoff RepulsiveChaos

/-- On shifts of the initial position by h times the increment and of
the velocity by the unscaled increment, each of the first three spatial
derivatives of the reference position gains the full lag scale v.
The constants are independent of both launch marks. -/
theorem lagReference_bounds (C : ℝ) (hC : 0≤C) :
    ∃ B : ℝ, 0≤B ∧ ∀ {T pad c : ℝ} {f : ℝ → Phase → ℝ}
      {φ : ℝ → ℝ → Phase → Phase}, ChaosData T pad C c f →
      ReferenceFlow T pad f φ → ∀ {t v h : ℝ}, 0<v → v≤1 → 0≤h → h≤v →
      t∈paddedWindow T pad → (∀ σ∈Icc (0:ℝ) 1,t+v*σ∈Icc (-pad/2) (T+pad/2)) →
      ∀ z : Phase, ∀ u∈Icc (0:ℝ) v,
        let G := fun e : Phase=>φ (t+u) t (z+(h • e.1,e.2))
        ContDiff ℝ 3 G ∧
        ∀ n,1≤n → n≤3 → ∀ e,
          ‖iteratedFDeriv ℝ n (fun e=>(G e).1) e‖≤B*v ∧
          ‖iteratedFDeriv ℝ n (fun e=>(G e).2) e‖≤B := by
  obtain ⟨B,hB,hflow⟩ := lagKinetic_flow_uniform C hC
  refine ⟨B,hB,?_⟩
  intro T pad c f φ hf hφ t v h hv hv1 hh hhv ht hwin z u hu
  let E₀ := clampedField T pad f
  obtain ⟨hE,hD,hEb⟩ := clampedField_jets hf
  obtain ⟨ψ,hψ,hψb⟩ := hflow E₀ ⟨hE,hD⟩ (fun t n _ hn x=>hEb t n hn x) t v hv.le hv1
  let σ := u/v
  have hσ : σ∈Icc (0:ℝ) 1 := ⟨div_nonneg hu.1 hv.le,(div_le_iff₀ hv).mpr (by simpa using hu.2)⟩
  have hσeq : v*σ=u := by dsimp [σ]; field_simp
  obtain ⟨hc,hb⟩ := hψb σ hσ
  let L : Phase →L[ℝ] Phase :=
    ((h/v) • ContinuousLinearMap.fst ℝ Pos Pos).prod (ContinuousLinearMap.snd ℝ Pos Pos)
  let b : Phase := (v⁻¹ • z.1,z.2)
  let P : Phase →L[ℝ] Pos := v • ContinuousLinearMap.fst ℝ Pos Pos
  let V : Phase →L[ℝ] Pos := ContinuousLinearMap.snd ℝ Pos Pos
  have hL : ‖L‖≤1 := L.opNorm_le_bound zero_le_one fun e=>by
    change ‖((h/v) • e.1,e.2)‖≤1*‖e‖
    rw [Prod.norm_def,one_mul,norm_smul,Real.norm_of_nonneg (div_nonneg hh hv.le)]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) ((div_le_iff₀ hv).mpr (by simpa using hhv))).trans (norm_fst_le e)) (norm_snd_le e)
  have hP : ‖P‖≤v := P.opNorm_le_bound hv.le fun e=>by
    change ‖v • e.1‖≤v*‖e‖
    rw [norm_smul,Real.norm_of_nonneg hv.le]
    exact mul_le_mul_of_nonneg_left (norm_fst_le e) hv.le
  have hV : ‖V‖≤1 := V.opNorm_le_bound zero_le_one fun e=>by simpa [V] using norm_snd_le e
  let H := fun e=>ψ σ 0 (L e+b)
  have he (e : Phase) : H e =
      (v⁻¹ • (φ (t+u) t (z+(h • e.1,e.2))).1,(φ (t+u) t (z+(h • e.1,e.2))).2) := by
    have hmatch := lagReference_match hf hφ hv hv1 ht hwin hψ (z+(h • e.1,e.2)) σ hσ
    rw [hσeq] at hmatch
    unfold H
    rw [show L e+b=(v⁻¹ • (z+(h • e.1,e.2)).1,(z+(h • e.1,e.2)).2) from by
      change ((h/v) • e.1+v⁻¹ • z.1,e.2+z.2) = (v⁻¹ • (z.1+h • e.1),z.2+e.2)
      rw [smul_add,smul_smul,show v⁻¹*h=h/v by rw [div_eq_mul_inv,mul_comm],add_comm ((h/v) • e.1),add_comm e.2]]
    exact hmatch
  have hpos : (fun e : Phase=>(φ (t+u) t (z+(h • e.1,e.2))).1) = P ∘ H := by
    funext e
    change _ = v • (H e).1
    rw [he,smul_smul,mul_inv_cancel₀ hv.ne',one_smul]
  have hvel : (fun e : Phase=>(φ (t+u) t (z+(h • e.1,e.2))).2) = V ∘ H := by
    funext e
    change _ = (H e).2
    rw [he]
  have hH : ContDiff ℝ 3 H := hc.comp (L.contDiff.add contDiff_const)
  dsimp only
  refine ⟨?_,?_⟩
  · have hpc := P.contDiff.comp hH
    have hvc := V.contDiff.comp hH
    rw [← hpos] at hpc
    rw [← hvel] at hvc
    exact hpc.prodMk hvc
  intro n hn hn3 e
  have hHb : ‖iteratedFDeriv ℝ n H e‖≤B :=
    (norm_iteratedFDeriv_affine_le (ψ σ 0) L b n (hc.of_le (by exact_mod_cast hn3)) e).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans (hb n hn hn3 _))
  rw [hpos,hvel]
  constructor
  · exact (P.norm_iteratedFDeriv_comp_left hH.contDiffAt (by exact_mod_cast hn3)).trans
      ((mul_le_mul hP hHb (norm_nonneg _) hv.le).trans_eq (mul_comm _ _))
  · exact (V.norm_iteratedFDeriv_comp_left hH.contDiffAt (by exact_mod_cast hn3)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hV).trans hHb)

end ChaosF.Proofs
