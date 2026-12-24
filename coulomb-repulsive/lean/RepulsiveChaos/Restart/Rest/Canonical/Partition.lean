module
public import RepulsiveChaos.Likelihood.Average

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Add the two closed lag integrals, using the null shared endpoint. -/
theorem time_integral_partition (r τ : ℝ) (hr : 0≤r) (hrτ : r≤τ)
    (g : ℝ → ℝ) (hg : IntegrableOn g (Icc 0 τ)) :
    (∫ u in Icc 0 τ,g u) = (∫ u in Icc 0 r,g u)+∫ u in Icc r τ,g u := by
  have h1 : IntervalIntegrable g volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr).2 (hg.mono_set (Icc_subset_Icc le_rfl hrτ))
  have h2 : IntervalIntegrable g volume r τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hrτ).2 (hg.mono_set (Icc_subset_Icc hr le_rfl))
  have h := intervalIntegral.integral_add_adjacent_intervals h1 h2
  simpa only [intervalIntegral.integral_of_le hr,intervalIntegral.integral_of_le hrτ,
    intervalIntegral.integral_of_le (hr.trans hrτ),← integral_Icc_eq_integral_Ioc] using h.symm

/-- CP1 algebra before the time split. The finite kernel partition has a
distinguished residual kernel, then m ordinary kernels. -/
theorem weighted_kernel_partition {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase} (hφ : TransportsReference T pad f φ)
    {t τ : ℝ} (hw : averagingWindow T pad τ t) (N : ℕ) (K K₀ : Pos → Pos) (m : ℕ)
    (ks : Fin m → Pos → Pos) (hK₀ : Continuous K₀) (hodd₀ : ∀ x,K₀ (-x)= -K₀ x)
    (hb₀ : ∃ M : ℝ,∀ x,‖K₀ x‖≤M) (hc : ∀ k,Continuous (ks k))
    (ho : ∀ k x,ks k (-x)= -ks k x) (hb : ∀ k,∃ M : ℝ,∀ x,‖ks k x‖≤M)
    (hK : ∀ x,K x=K₀ x+∑ k,ks k x) (w : ℝ → ℝ) (hW : Continuous w) (z z' : Phase) :
    charge N*(∫ u in Icc 0 τ,w u*centredScore f K (t+u) (φ (t+u) t z) (φ (t+u) t z')) =
    charge N*(∫ u in Icc 0 τ,w u*centredScore f K₀ (t+u) (φ (t+u) t z) (φ (t+u) t z'))+
      ∑ k,charge N*(∫ u in Icc 0 τ,w u*centredScore f (ks k) (t+u) (φ (t+u) t z) (φ (t+u) t z')) := by
  have htw : t∈paddedWindow T pad := hw.2.1 ⟨le_rfl,by linarith [hw.2.2]⟩
  let P : ℕ → Pos → Pos := fun n =>
    match n with
    | 0 => K₀
    | n+1 => if h : n<m then ks ⟨n,h⟩ else 0
  have hP0 : P 0=K₀ := rfl
  have hPs (i : Fin m) : P (i.val+1)=ks i := by simp [P,i.isLt]
  have hsum (x : Pos) : K x=∑ j∈Finset.range (m+1),P j x := by
    rw [hK,Finset.sum_range_succ',hP0,add_comm (K₀ x)]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => by rw [hPs i])
  have hPc : ∀ j∈Finset.range (m+1),Continuous (P j) := by
    intro j hj
    cases j with
    | zero => exact hK₀
    | succ j =>
      have hj' : j<m := by simp only [Finset.mem_range] at hj;omega
      simpa [P,hj'] using hc ⟨j,hj'⟩
  have hPo : ∀ j∈Finset.range (m+1),∀ x,P j (-x) = -P j x := by
    intro j hj
    cases j with
    | zero => exact hodd₀
    | succ j =>
      have hj' : j<m := by simp only [Finset.mem_range] at hj;omega
      simpa [P,hj'] using ho ⟨j,hj'⟩
  have hPb : ∀ j∈Finset.range (m+1),∃ M : ℝ,∀ x,‖P j x‖≤M := by
    intro j hj
    cases j with
    | zero => exact hb₀
    | succ j =>
      have hj' : j<m := by simp only [Finset.mem_range] at hj;omega
      simpa [P,hj'] using hb ⟨j,hj'⟩
  rw [pc_time_integral_sum hf hφ.1 htw hw.2.1 hsum hPc hPo hPb hW z z',
    Finset.mul_sum, Finset.sum_range_succ',hP0, add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => by rw [hPs i])

end RepulsiveChaos.RestartRest
