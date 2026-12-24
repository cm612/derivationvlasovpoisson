module
public import ChaosF.Section5.Proofs.Jet3Operations
public import ChaosF.Section5.Proofs.TangentClip
public import CoulombCutoff.Setting.PhaseSpace

@[expose] public section
namespace ChaosF.Proofs
open CoulombCutoff Set
open scoped NNReal

/-- Scale time by the lag v and position by v; the new velocity is the
actual one, so the spatial derivative bounds are uniform even at very
large absolute velocities. -/
noncomputable def lagKinetic (E₀ : ℝ → Pos → Pos) (t v u : ℝ) (p : Phase) : Phase :=
  (p.2,v • E₀ (t+v*u) (v • p.1))

lemma lagKinetic_jet3 (E₀ : ℝ → Pos → Pos) (hE : Jet3 E₀) (t v : ℝ) :
    Jet3 (lagKinetic E₀ t v) := by
  let L := v • ContinuousLinearMap.fst ℝ Pos Pos
  let V := ContinuousLinearMap.snd ℝ Pos Pos
  let M := v • ContinuousLinearMap.id ℝ Pos
  have h1 : Jet3 (fun _ p=>V p) := Jet3.constParam V.contDiff
  have h2 := (((hE.retime (fun u=>t+v*u) (by fun_prop)).pre L).post M)
  exact h1.prod h2

lemma lagKinetic_derivatives (E₀ : ℝ → Pos → Pos) (hE : Jet3 E₀)
    (C : ℝ) (hC : 0 ≤ C) (hEb : ∀ t n,1≤n → n≤3 → ∀ x,‖iteratedFDeriv ℝ n (E₀ t) x‖≤C)
    (t v u : ℝ) (hv : 0≤v) (hv1 : v≤1) (n : ℕ) (hn : 1≤n) (hn3 : n≤3) (p : Phase) :
    ‖iteratedFDeriv ℝ n (lagKinetic E₀ t v u) p‖ ≤ 1+C := by
  let L := v • ContinuousLinearMap.fst ℝ Pos Pos
  let V := ContinuousLinearMap.snd ℝ Pos Pos
  let M := v • ContinuousLinearMap.id ℝ Pos
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z=>by
    change ‖v • z.1‖ ≤ 1*‖z‖
    rw [norm_smul,Real.norm_of_nonneg hv,one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv1).trans (norm_fst_le z)
  have hV : ‖V‖ ≤ 1 := V.opNorm_le_bound zero_le_one fun z=>by simpa [V] using norm_snd_le z
  have hM : ‖M‖ ≤ 1 := M.opNorm_le_bound zero_le_one fun z=>by
    change ‖v • z‖ ≤ 1*‖z‖
    rw [norm_smul,Real.norm_of_nonneg hv,one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hv1
  have hEc := hE.contDiff (t+v*u)
  have hAff : ‖iteratedFDeriv ℝ n (E₀ (t+v*u) ∘ L) p‖ ≤ C := by
    have hh := norm_iteratedFDeriv_affine_le (E₀ (t+v*u)) L 0 n (hEc.of_le (by exact_mod_cast hn3)) p
    simp only [add_zero] at hh
    exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans (hEb _ n hn hn3 _))
  have hAc : ContDiff ℝ 3 (E₀ (t+v*u) ∘ L) := hEc.comp L.contDiff
  have hAb : ‖iteratedFDeriv ℝ n (M ∘ (E₀ (t+v*u) ∘ L)) p‖ ≤ C :=
    (M.norm_iteratedFDeriv_comp_left hAc.contDiffAt (by exact_mod_cast hn3)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hM).trans hAff)
  have hVe : fderiv ℝ (V : Phase→Pos) = fun _=>V := funext fun x=>V.fderiv
  have hVb : ‖iteratedFDeriv ℝ n (V : Phase→Pos) p‖ ≤ 1 := by
    interval_cases n
    · rw [norm_iteratedFDeriv_one,V.fderiv]
      exact hV
    · rw [← norm_iteratedFDeriv_fderiv,hVe,norm_iteratedFDeriv_one]
      rw [show (fun _ : Phase=>V) = Function.const Phase V from rfl,fderiv_const]
      simp
    · rw [← norm_iteratedFDeriv_fderiv,hVe]
      rw [iteratedFDeriv_const_of_ne (by decide : (2:ℕ) ≠ 0)]
      norm_num
  change ‖iteratedFDeriv ℝ n (fun z=>(V z,(M ∘ (E₀ (t+v*u) ∘ L)) z)) p‖ ≤ _
  rw [iteratedFDeriv_prodMk (V.contDiff.contDiffAt (n:=3)) ((M.contDiff.comp hAc).contDiffAt) (by exact_mod_cast hn3),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le (hVb.trans (by linarith)) (hAb.trans (by linarith))

/-- Uniform regularity of the rescaled flow on the unit forward interval. -/
theorem lagKinetic_flow_uniform (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0≤B ∧ ∀ E₀ : ℝ → Pos → Pos, Jet3 E₀ →
      (∀ t n,1≤n → n≤3 → ∀ x,‖iteratedFDeriv ℝ n (E₀ t) x‖≤C) →
      ∀ t v,0≤v → v≤1 →
      ∃ ψ : ℝ → ℝ → Phase → Phase, IsTimeDepFlow (lagKinetic E₀ t v) ψ ∧
        ∀ u∈Icc (0:ℝ) 1,ContDiff ℝ 3 (ψ u 0) ∧ ∀ n,1≤n → n≤3 → ∀ p,
          ‖iteratedFDeriv ℝ n (ψ u 0) p‖≤B := by
  let K : ℝ≥0 := ⟨1+C,by positivity⟩
  obtain ⟨B,hB,hφ⟩ := flow_C3_uniform (E:=Phase) K
  refine ⟨B,hB,?_⟩
  intro E₀ hE hEb t v hv hv1
  let F := lagKinetic E₀ t v
  have hF := lagKinetic_jet3 E₀ hE t v
  have hFb (u : ℝ) (n : ℕ) (hn : 1≤n) (hn3 : n≤3) (p : Phase) :
      ‖iteratedFDeriv ℝ n (F u) p‖≤K := lagKinetic_derivatives E₀ hE C hC hEb t v u hv hv1 n hn hn3 p
  have hLip (u : ℝ) : LipschitzWith K (F u) :=
    lipschitzWith_of_nnNorm_fderiv_le (hF.first.first.diff u)
      (fun x=>by exact_mod_cast (show ‖fderiv ℝ (F u) x‖≤K by rw [← norm_iteratedFDeriv_one]; exact hFb u 1 (by norm_num) (by norm_num) x))
  obtain ⟨ψ,hψ⟩ := exists_flow_of_lipschitz_timedep hF.first.first.joint hLip
  refine ⟨ψ,hψ,fun u hu=>?_⟩
  exact hφ F hF.first hF.deriv hFb ψ hψ 0 u hu.1 (by simpa using hu.2)

end ChaosF.Proofs
