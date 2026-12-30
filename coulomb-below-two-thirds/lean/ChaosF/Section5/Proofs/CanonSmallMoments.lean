module
public import ChaosF.Gen.KernelPiece
public import ChaosF.Section5.Proofs.CanonSmallFamily
public import ChaosF.Section5.Proofs.AvgShellMoments

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos

set_option maxHeartbeats 700000 in
/-- Aggregate sharp small-radius caps and row means, with no logarithmic
loss, for either of the two averaging weights. -/
theorem canon_small_moments (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad C c : ℝ) :
    ∃ M : ℝ,0<M ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad C c → E.T=T →
      ∀ N : ℕ,N₀≤N → 2≤N → ∀ t∈Icc 0 T,∀ R : ℝ,scRho N≤R → R≤scTau N →
      ∀ K : Pos → Pos,ContDiff ℝ (⊤:ℕ∞) K →
      (∃ g : ℝ → ℝ,∀ x,K x=g ‖x‖ • x) →
      (∀ j : ℕ,∀ x,‖iteratedFDeriv ℝ j K x‖≤Bs j*(scRho N+‖x‖)^(-(2+(j:ℝ)))) →
      ∀ w : ℝ → ℝ,Continuous w → (∀ u∈Icc 0 (scTau N),|w u|≤1) →
      let H := gen_pcI E.s E.f E.φ (radialForce χ K R) t (scTau N) w
      Measurable (Function.uncurry H) ∧ (∀ z z',|H z z'|≤M/scRho N) ∧
        ∀ z,Integrable (H z) (markLaw E.f t) ∧ ∫ z',|H z z'| ∂markLaw E.f t ≤ M*scTau N*R := by
  obtain ⟨B,hB,hfam⟩ := canon_small_family χ hχ Bs
  obtain ⟨M,hM,N₁,hMom⟩ := avg_shell_moments T pad C c
  by_cases hp : 0<pad
  · obtain ⟨N₂,hN₂⟩ := visit_tau_small (pad/2) (by positivity)
    refine ⟨3*(M*B),by positivity,max N₁ N₂,?_⟩
    intro E hE hT N hN h2 t ht R hρR hRτ K hK hKr hKb w hw hw1
    let τ := scTau N
    let ρ := scRho N
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hρ : 0<ρ := Real.rpow_pos_of_pos hn _
    have hτ : 0<τ := Real.rpow_pos_of_pos hn _
    have hτpad : τ≤pad/2 := hN₂ N (by omega)
    have htW : t∈paddedWindow E.T pad := by rw [hT]; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hcov : Icc t (t+τ) ⊆ paddedWindow E.T pad := by
      intro u hu
      rw [hT]
      exact ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
    obtain ⟨J,P,r,hKsum,hInv,hSum,hProps⟩ := hfam ρ R hρ hρR K hK hKr hKb
    let H := fun j=>gen_pcI E.s E.f E.φ (P j) t τ w
    have hEach (j : ℕ) (hj : j∈Finset.range (J+1)) := by
      obtain ⟨ha,hb,hc,hd,he,hf⟩ := hProps j (Finset.mem_range.mp hj)
      exact hMom E hE hT N (by omega) h2 t ht (r j) (hρ.trans_le ha) (hb.trans hRτ)
        (P j) hc hd B hB he hf w hw hw1
    have hEq : gen_pcI E.s E.f E.φ (radialForce χ K R) t τ w = fun z z'=>∑ j ∈ Finset.range (J+1),H j z z' := by
      funext z z'
      have hb (j : ℕ) (hj : j∈Finset.range (J+1)) : ∃ M : ℝ,∀ x,‖P j x‖≤M :=
        ⟨B/(r j)^2,(hProps j (Finset.mem_range.mp hj)).2.2.2.2.1⟩
      exact gen_pc_time_integral_sum hE.data.toDensData hE.vel hE.flow htW hcov hKsum
        (fun j hj=>(hProps j (Finset.mem_range.mp hj)).2.2.1)
        (fun j hj=>(hProps j (Finset.mem_range.mp hj)).2.2.2.1) hb hw z z'
    rw [hEq]
    have hmeas : Measurable (Function.uncurry (fun z z'=>∑ j ∈ Finset.range (J+1),H j z z')) :=
      Finset.measurable_sum _ fun j hj=>(hEach j hj).1
    refine ⟨hmeas,?_,?_⟩
    · intro z z'
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj=>(hEach j hj).2.2.2.1 z z').trans ?_)
      simp only [div_eq_mul_inv,← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hInv (by positivity)).trans_eq (by ring)
    · intro z
      have hInt : ∀ j∈Finset.range (J+1),Integrable (H j z) (markLaw E.f t) :=
        fun j hj=>((hEach j hj).2.2.1 z).1
      have hI := integrable_finsetSum _ hInt
      refine ⟨hI,?_⟩
      have hAbsI : Integrable (fun z'=>∑ j ∈ Finset.range (J+1),|H j z z'|) (markLaw E.f t) :=
        integrable_finsetSum _ fun j hj=>(hInt j hj).abs
      refine (integral_mono hI.abs hAbsI (fun z'=>Finset.abs_sum_le_sum_abs _ _)).trans ?_
      rw [integral_finsetSum _ fun j hj=>(hInt j hj).abs]
      refine (Finset.sum_le_sum fun j hj=>(hEach j hj).2.2.2.2 z).trans ?_
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq (by ring)
  · exact ⟨1,one_pos,0,fun E hE=>False.elim (hp hE.data.pad_pos)⟩

end ChaosF.Proofs
