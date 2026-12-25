module

public import ChaosF.Section7.Proofs.SignedIncrRadialJets
public import ChaosF.Section7.Proofs.SignedIncrTwoJetProduct

@[expose] public section
namespace ChaosF.S7
open Set Metric Filter
open scoped ContDiff Topology

/-- With velocity frozen, positive-order derivatives of the
normalized spatial gate gain an inverse-distance factor. -/
theorem signed_incr_psi_jets (φ : ℝ → ℝ) (hφ : RadialCutoff φ) (B : ℝ) (hB : 0≤B) :
    ∃ C : ℝ, 0≤C ∧ ∀ (rf rv v : ℝ), 1≤rf → 1≤rv → v∈Icc (0:ℝ) 1 →
      let f := fun z : Pos => φ (‖z‖/rf)
      let g := fun z : Pos => φ (‖z‖/rv)
      let Ψ := fun z => f z+(1-f z)*g z*v
      ContDiff ℝ 2 Ψ ∧ (∀ z, Ψ z∈Icc (0:ℝ) 1) ∧
      ∀ (x X : Pos), ‖x-X‖≤B → ∀ j : ℕ, 1≤j → j≤2 →
        ‖iteratedFDeriv ℝ j Ψ x‖≤ C/(1+‖X‖) := by
  obtain ⟨K,hK,hφj⟩ := signed_incr_radial_profile_jets φ 1 2 one_pos (by norm_num)
    (hφ.smooth.of_le (by norm_num))
    (fun t ht => (hφ.inner t ht).trans (hφ.inner 0 zero_le_one).symm)
    (fun t ht => (hφ.outer t ht).trans (hφ.outer 2 le_rfl).symm)
  let A := K*(3+B)
  have hA : 0≤A := by unfold A; positivity
  refine ⟨3*A+2*A^2,by positivity,?_⟩
  intro rf rv v hrf hrv hv
  let f := fun z : Pos => φ (‖z‖/rf)
  let g := fun z : Pos => φ (‖z‖/rv)
  let u := fun z => 1-f z
  let p := fun z => u z*g z
  let Ψ := fun z => f z+v*p z
  have hfc := (hφj rf (zero_lt_one.trans_le hrf)).1
  have hgc := (hφj rv (zero_lt_one.trans_le hrv)).1
  have huc : ContDiff ℝ 2 u := contDiff_const.sub hfc
  have hpc : ContDiff ℝ 2 p := huc.mul hgc
  have hΨ : (fun z => f z+(1-f z)*g z*v) = Ψ := by funext z; unfold Ψ p u; ring
  change ContDiff ℝ 2 (fun z => f z+(1-f z)*g z*v) ∧ _ ∧ _
  rw [hΨ]
  refine ⟨hfc.add (contDiff_const.mul hpc),fun z => ?_,?_⟩
  · have hf₀ := hφ.range (‖z‖/rf)
    have hg₀ := hφ.range (‖z‖/rv)
    have hp₀ : 0≤g z*v ∧ g z*v≤1 := ⟨mul_nonneg hg₀.1 hv.1,mul_le_one₀ hg₀.2 hv.1 hv.2⟩
    refine ⟨?_,?_⟩
    · unfold Ψ p u
      exact add_nonneg hf₀.1 (mul_nonneg hv.1 (mul_nonneg (sub_nonneg.mpr hf₀.2) hg₀.1))
    · calc
        Ψ z = f z+(1-f z)*(g z*v) := by unfold Ψ p u; ring
        _ ≤ f z+(1-f z)*1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hp₀.2 (sub_nonneg.mpr hf₀.2))
        _ = _ := by ring
  · intro x X hX j hj hj'
    let W := 1+‖X‖
    let D := A/W
    have hW : 0<W := by unfold W; positivity
    have hW₁ : 1≤W := by unfold W; linarith [norm_nonneg X]
    have hD : 0≤D := div_nonneg hA hW.le
    have hRad (r : ℝ) (hr : 1≤r) (n : ℕ) (hn : 1≤n) (hn' : n≤2) :
        ‖iteratedFDeriv ℝ n (fun z : Pos => φ (‖z‖/r)) x‖ ≤ D := by
      have hr' : 0<r := one_pos.trans_le hr
      by_cases hx : ‖x‖≤2*r
      · have hpow : r⁻¹^n ≤ r⁻¹ := by
          have hnn : 1 ≤ n := hn
          have hh := inv_le_one_of_one_le₀ hr
          exact (pow_le_pow_of_le_one (inv_nonneg.mpr hr'.le) hh hnn).trans_eq (pow_one _)
        have hnear : W≤(3+B)*r := by
          have ht := norm_add_le x (X-x)
          rw [show x+(X-x)=X by abel,norm_sub_rev] at ht
          unfold W
          nlinarith [mul_nonneg hB (sub_nonneg.mpr hr)]
        refine ((hφj r hr').2 x n hn hn' |>.trans (mul_le_mul_of_nonneg_left hpow hK)).trans ?_
        unfold D A
        rw [←div_eq_mul_inv]
        exact (div_le_div_iff₀ hr' hW).2 (by
          nlinarith [mul_le_mul_of_nonneg_left hnear hK])
      · have hflat : (fun z : Pos => φ (‖z‖/r)) =ᶠ[nhds x] fun _ => 0 := by
          have hx' : 2*r<‖x‖ := lt_of_not_ge hx
          filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx')] with z hz
          exact hφ.outer _ ((le_div_iff₀ hr').2 hz.le)
        rw [(hflat.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_const_of_ne (by omega : n≠0)]
        simpa using hD
    have hG₀ : ‖g x‖≤1 := by
      rw [Real.norm_of_nonneg (hφ.range _).1]
      exact (hφ.range _).2
    have hU₀ : ‖u x‖≤1 := by
      have hh := hφ.range (‖x‖/rf)
      unfold u f
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hh.2)]
      exact sub_le_self _ hh.1
    have hU (n : ℕ) (hn : 1≤n) (hn' : n≤2) : ‖iteratedFDeriv ℝ n u x‖≤D := by
      change ‖iteratedFDeriv ℝ n ((fun _ : Pos => 1)-f) x‖≤D
      rw [iteratedFDeriv_sub_apply contDiffAt_const
        ((hfc.of_le (by exact_mod_cast hn')).contDiffAt)]
      rw [iteratedFDeriv_const_of_ne (by omega : n≠0),Pi.zero_apply,zero_sub,norm_neg]
      exact hRad rf hrf n hn hn'
    obtain ⟨hp₁,hp₂⟩ := signed_incr_twojet_product u g huc hgc x 1 D D 1 D D
      hU₀ (hU 1 (by norm_num) (by norm_num)) (hU 2 (by norm_num) (by norm_num))
      hG₀ (hRad rv hrv 1 (by norm_num) (by norm_num)) (hRad rv hrv 2 (by norm_num) (by norm_num))
    have hp (n : ℕ) (hn : 1≤n) (hn' : n≤2) : ‖iteratedFDeriv ℝ n p x‖≤2*D+2*D^2 := by
      interval_cases n
      · exact hp₁.trans (by nlinarith)
      · exact hp₂.trans_eq (by ring)
    have hcast : (j : ℕ∞ω)≤2 := by exact_mod_cast hj'
    change ‖iteratedFDeriv ℝ j (f+fun z => v*p z) x‖≤_
    rw [iteratedFDeriv_add_apply (hfc.of_le hcast).contDiffAt
      ((contDiff_const.mul (hpc.of_le hcast)).contDiffAt)]
    change ‖iteratedFDeriv ℝ j f x+iteratedFDeriv ℝ j (fun z => v • p z) x‖≤_
    rw [iteratedFDeriv_const_smul_apply' ((hpc.of_le hcast).contDiffAt)]
    refine (norm_add_le (iteratedFDeriv ℝ j f x) (v • iteratedFDeriv ℝ j p x)).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hv.1]
    refine (add_le_add (hRad rf hrf j hj hj')
      ((mul_le_of_le_one_left (norm_nonneg _) hv.2).trans (hp j hj hj'))).trans ?_
    have hD₂ : D^2≤A^2/W := by
      unfold D
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hW
        (by nlinarith [mul_nonneg hW.le (sub_nonneg.mpr hW₁)])
    calc
      _ ≤ 3*D+2*(A^2/W) := by linarith
      _ = _ := by unfold D; ring

end ChaosF.S7
