module
public import ChaosF.Section5.Proofs.MidShellBump
public import ChaosF.Section5.Proofs.TangentFlowC3

@[expose] public section
namespace ChaosF.Proofs
open Set Filter CoulombCutoff RepulsiveChaos
open scoped Topology

/-- Annular derivative bound for the smoothed kernel on r/2≤|x|. -/
lemma mid_annulus_bound (ρ r xnorm : ℝ) (hρ : 0<ρ) (hr : 0<r) (hx : r/2≤xnorm)
    (j : ℕ) : (ρ+xnorm)^(-(2+(j:ℝ))) ≤ (4*2^j)*(r^j*max r ρ^2)⁻¹ := by
  let a := max r ρ
  have ha : 0<a := hr.trans_le (le_max_left _ _)
  have hp : 0<ρ+xnorm := by linarith
  have hpa : a/2≤ρ+xnorm := by
    dsimp [a]
    apply (div_le_iff₀ (by norm_num : 0<(2:ℝ))).mpr
    exact max_le (by linarith) (by linarith)
  have hpr : r/2≤ρ+xnorm := by linarith
  have h1 : (ρ+xnorm)⁻¹≤2/a := by
    exact (inv_anti₀ (by positivity : 0<a/2) hpa).trans_eq (by field_simp)
  have h2 : (ρ+xnorm)⁻¹≤2/r := (inv_anti₀ (by positivity : 0<r/2) hpr).trans_eq (by field_simp)
  rw [Real.rpow_neg hp.le,Real.rpow_add hp,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_natCast,mul_inv_rev,← inv_pow,← inv_pow]
  change _≤(4*2^j)*(r^j*a^2)⁻¹
  calc
    _ ≤ (2/r)^j*(2/a)^2 := mul_le_mul (pow_le_pow_left₀ (by positivity) h2 j)
      (pow_le_pow_left₀ (by positivity) h1 2) (by positivity) (by positivity)
    _ = _ := by rw [div_pow,div_pow]; field_simp; ring

/-- All dyadic shell cutoffs of a smoothed force satisfy one uniform
derivative sequence. The constants depend only on χ and the original
derivative sequence, not on the two scales. -/
theorem mid_shell_bounds (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) :
    ∃ Bs' : ℕ → ℝ, ∀ ρ r,0<ρ → 0<r →
      ∀ K : Pos → Pos, ContDiff ℝ (⊤:ℕ∞) K →
        (∃ g : ℝ → ℝ,∀ x,K x=g ‖x‖ • x) →
        (∀ j : ℕ,∀ x,‖iteratedFDeriv ℝ j K x‖≤Bs j*(ρ+‖x‖)^(-(2+(j:ℝ)))) →
        let Q := fun x=>(χ (‖x‖/r)-χ (2*‖x‖/r)) • K x
        ContDiff ℝ (⊤:ℕ∞) Q ∧ (∃ g : ℝ → ℝ,∀ x,Q x=g ‖x‖ • x) ∧
        (∀ x,2*r<‖x‖ → Q x=0) ∧
        ∀ j : ℕ,∀ x,‖iteratedFDeriv ℝ j Q x‖≤Bs' j*(r^j*max r ρ^2)⁻¹ := by
  obtain ⟨D,hD⟩ := midBump_uniform χ hχ
  let Bs' := fun j=>∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*D i*(max 0 (Bs (j-i))*(4*(2:ℝ)^(j-i)))
  refine ⟨Bs',?_⟩
  intro ρ r hρ hr K hK hrad hb
  let L : Pos →L[ℝ] Pos := r⁻¹ • ContinuousLinearMap.id ℝ Pos
  let U := midBump χ ∘ L
  let Q := fun x=>U x • K x
  have hL : ‖L‖≤r⁻¹ := L.opNorm_le_bound (by positivity) fun y=>by
    change ‖r⁻¹ • y‖≤r⁻¹*‖y‖
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have hU : ContDiff ℝ (⊤:ℕ∞) U := (midBump_smooth χ hχ).comp L.contDiff
  have he (x : Pos) : U x=χ (‖x‖/r)-χ (2*‖x‖/r) := by
    change χ ‖r⁻¹ • x‖-χ (2*‖r⁻¹ • x‖)=_
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_eq_mul_inv,div_eq_mul_inv]
    ring_nf
  have hQeq : (fun x=>(χ (‖x‖/r)-χ (2*‖x‖/r)) • K x)=Q := by funext x; rw [← he]
  rw [hQeq]
  refine ⟨hU.smul hK,?_,?_,?_⟩
  · obtain ⟨g,hg⟩ := hrad
    refine ⟨fun u=>(χ (u/r)-χ (2*u/r))*g u,fun x=>?_⟩
    unfold Q
    rw [he,hg,smul_smul]
  · intro x hx
    have hh : 2≤‖L x‖ := by
      change 2≤‖r⁻¹ • x‖
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div]
      exact (le_div_iff₀ hr).mpr (by linarith)
    unfold Q U
    simp only [Function.comp_apply]
    rw [midBump_zero χ hχ _ (Or.inr hh),zero_smul]
  intro j x
  have hB' : 0≤Bs' j := Finset.sum_nonneg fun i _=>by positivity [(hD i).1]
  by_cases hout : ‖x‖<r/2 ∨ 2*r<‖x‖
  · have hzero : Q =ᶠ[𝓝 x] fun _=>0 := by
      rcases hout with hh|hh
      · filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds hh)] with y hy
        have hh' : ‖L y‖≤1/2 := by
          change ‖r⁻¹ • y‖≤1/2
          rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div]
          exact (div_le_iff₀ hr).mpr (by linarith [hy.le])
        unfold Q U
        simp only [Function.comp_apply]
        rw [midBump_zero χ hχ _ (Or.inl hh'),zero_smul]
      · filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hh)] with y hy
        have hh' : 2≤‖L y‖ := by
          change 2≤‖r⁻¹ • y‖
          rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div]
          exact (le_div_iff₀ hr).mpr (by linarith [hy.le])
        unfold Q U
        simp only [Function.comp_apply]
        rw [midBump_zero χ hχ _ (Or.inr hh'),zero_smul]
    rw [(hzero.iteratedFDeriv ℝ j).eq_of_nhds]
    have h0 : iteratedFDeriv ℝ j (fun _ : Pos=>(0:Pos)) x=0 := by
      cases j with
      | zero => simp
      | succ j => rw [iteratedFDeriv_succ_const]; rfl
    rw [h0,norm_zero]
    positivity
  · have hx : r/2≤‖x‖ := le_of_not_gt (fun hh=>hout (Or.inl hh))
    have hUb (i : ℕ) : ‖iteratedFDeriv ℝ i U x‖≤D i*(r^i)⁻¹ := by
      have h := norm_iteratedFDeriv_affine_le (midBump χ) L 0 i
        ((midBump_smooth χ hχ).of_le (by simp)) x
      simp only [add_zero] at h
      refine h.trans ?_
      rw [← inv_pow]
      exact mul_le_mul ((hD i).2 _) (pow_le_pow_left₀ (norm_nonneg _) hL i) (by positivity) (hD i).1
    have hKb (i : ℕ) : ‖iteratedFDeriv ℝ i K x‖≤max 0 (Bs i)*(4*(2:ℝ)^i)*(r^i*max r ρ^2)⁻¹ := by
      have h := mid_annulus_bound ρ r ‖x‖ hρ hr hx i
      exact (hb i x).trans ((mul_le_mul (le_max_right _ _) h (by positivity) (le_max_left _ _)).trans_eq (by ring))
    refine (norm_iteratedFDeriv_smul_le hU hK x (by simp)).trans ?_
    have hterm (i : ℕ) (hi : i∈Finset.range (j+1)) :
        (j.choose i:ℝ)*‖iteratedFDeriv ℝ i U x‖*‖iteratedFDeriv ℝ (j-i) K x‖ ≤
          ((j.choose i:ℝ)*D i*(max 0 (Bs (j-i))*(4*(2:ℝ)^(j-i))))*(r^j*max r ρ^2)⁻¹ := by
      have hij : i≤j := by simpa [Finset.mem_range] using hi
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hUb i) (by positivity)) (hKb (j-i)) (by positivity) (by positivity [(hD i).1])).trans_eq ?_
      rw [← show r^i*r^(j-i)=r^j by rw [← pow_add,Nat.add_sub_of_le hij]]
      field_simp
    exact (Finset.sum_le_sum hterm).trans_eq (by unfold Bs'; rw [Finset.sum_mul])

end ChaosF.Proofs
