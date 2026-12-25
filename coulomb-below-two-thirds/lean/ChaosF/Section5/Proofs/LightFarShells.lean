module
public import ChaosF.Section5.Proofs.LightScales
public import ChaosF.Section5.Proofs.CoefNearMass

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

noncomputable def lightFarRadius (k : ℕ) : ℝ := (2⁻¹:ℝ)^k

/-- Dyadic far shells with the last inner cutoff capped at h. -/
noncomputable def lightFarShell (χ : ℝ→ℝ) (K : Pos→Pos) (h : ℝ) (k : ℕ) (x : Pos) : Pos :=
  radialForce χ K (max h (lightFarRadius k)) x-radialForce χ K (max h (lightFarRadius (k+1))) x

theorem light_far_radius_pos (k : ℕ) : 0 < lightFarRadius k := by unfold lightFarRadius; positivity

theorem light_far_radius_succ (k : ℕ) : lightFarRadius (k+1)=lightFarRadius k/2 := by unfold lightFarRadius; rw [pow_succ]; ring

/-- All shell radii are in the frozen dyadic interval, and the last
inner endpoint is exactly the nominal h. -/
theorem light_far_shell_count (N : ℕ) (hN : 2 ≤ N) :
    ∃ J : ℕ, (J:ℝ) ≤ 5*logScale N ∧ 1 ≤ J ∧ lightFarRadius J < scH N ∧
      (∀ k < J,lightFarRadius k∈Icc (scH N) 1) := by
  obtain ⟨hh,_,_,_,_,_,_,hh1,_,_,_,_,_⟩ := future_step_scales N hN
  obtain ⟨K,hK,hKL⟩ := mid_dyadic_count N 1 hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he : (1:ℝ)/(N:ℝ) ≤ scH N := by
    unfold scH powScale
    have heq : (1:ℝ)/N=(N:ℝ)^(-1:ℝ) := by rw [one_div,Real.rpow_neg hn.le,Real.rpow_one]
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤N by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hCover : (1:ℝ)/2^K < scH N := (div_lt_div_of_pos_left one_pos hn (by simpa using hK)).trans_le he
  obtain ⟨J,hJ,hJh,hall⟩ := mid_dyadic_down 1 (scH N) one_pos hh K hCover
  have hJ0 : 1 ≤ J := by
    by_contra! he
    have hz : J=0 := by omega
    subst J
    simp at hJh
    linarith
  have heq (k : ℕ) : lightFarRadius k=(1:ℝ)/2^k := by unfold lightFarRadius; rw [inv_pow,one_div]
  refine ⟨J,(by exact_mod_cast hJ : (J:ℝ) ≤ K).trans (by norm_num at hKL; exact hKL),hJ0,heq J ▸ hJh,?_⟩
  intro k hk
  refine ⟨(heq k).symm ▸ hall k hk,?_⟩
  unfold lightFarRadius
  exact pow_le_one₀ (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)

/-- Exact telescoping of the far force into compact dyadic shells
and a bounded outer tail. -/
theorem light_far_shell_sum (χ : ℝ→ℝ) (K : Pos→Pos) (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (J : ℕ)
    (hJ : lightFarRadius J < h) (x : Pos) :
    K x-radialForce χ K h x=
      (K x-radialForce χ K 1 x)+∑ k∈range J,lightFarShell χ K h k x := by
  unfold lightFarShell
  have hsum : (∑ k∈range J,(radialForce χ K (max h (lightFarRadius k)) x-radialForce χ K (max h (lightFarRadius (k+1))) x))=
      radialForce χ K (max h (lightFarRadius 0)) x-radialForce χ K (max h (lightFarRadius J)) x := by
    clear hJ
    induction J with
    | zero => simp
    | succ j ih => rw [sum_range_succ,ih]; abel
  rw [hsum]
  have h0 : lightFarRadius 0=1 := by simp [lightFarRadius]
  rw [h0,max_eq_right hh1,max_eq_left hJ.le]
  abel

/-- Each compact shell is zero outside 2y, zero inside y/2,
and bounded by 4/y², uniformly in the core profile. -/
theorem light_far_shell_bound {χ ζ : ℝ→ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (k : ℕ) (hy : h ≤ lightFarRadius k) (x : Pos) :
    ‖lightFarShell χ (coreForce ζ ε) h k x‖ ≤ 4/(lightFarRadius k)^2 ∧
      (2*lightFarRadius k ≤ ‖x‖→lightFarShell χ (coreForce ζ ε) h k x=0) := by
  let y := lightFarRadius k
  let r := max h (lightFarRadius (k+1))
  have hy0 : 0 < y := light_far_radius_pos k
  have hr : 0 < r := hh.trans_le (le_max_left _ _)
  have hr1 : y/2 ≤ r := by unfold r y; rw [←light_far_radius_succ]; exact le_max_right _ _
  have hr2 : r ≤ y := max_le hy (by change lightFarRadius (k+1) ≤ y; rw [light_far_radius_succ]; linarith)
  have he : lightFarShell χ (coreForce ζ ε) h k x=(χ (‖x‖/y)-χ (‖x‖/r)) • coreForce ζ ε x := by
    unfold lightFarShell radialForce y r
    rw [max_eq_right hy,sub_smul]
  refine ⟨?_,?_⟩
  · by_cases hx : ‖x‖ ≤ y/2
    · have h1 : χ (‖x‖/y)=1 := hχ.inner _ ((div_le_one hy0).2 (by linarith))
      have h2 : χ (‖x‖/r)=1 := hχ.inner _ ((div_le_one hr).2 (hx.trans hr1))
      rw [he,h1,h2,sub_self,zero_smul,norm_zero]
      positivity
    · rw [he,norm_smul,Real.norm_eq_abs]
      have hχ1 := hχ.range (‖x‖/y)
      have hχ2 := hχ.range (‖x‖/r)
      have hdiff : |χ (‖x‖/y)-χ (‖x‖/r)| ≤ 1 := abs_le.mpr ⟨by linarith [hχ1.1,hχ2.2],by linarith [hχ1.2,hχ2.1]⟩
      have hnorm := xt_coreForce_norm hζ hε x
      calc
        _ ≤ ‖coreForce ζ ε x‖ := mul_le_of_le_one_left (norm_nonneg _) hdiff
        _ ≤ (‖x‖^2)⁻¹ := hnorm
        _ ≤ (y^2/4)⁻¹ := inv_anti₀ (by positivity) (by nlinarith [not_le.mp hx,norm_nonneg x])
        _ = _ := by unfold y; ring
  · intro hx
    have h1 : χ (‖x‖/y)=0 := hχ.outer _ ((le_div_iff₀ hy0).2 (by exact hx))
    have h2 : χ (‖x‖/r)=0 := hχ.outer _ ((le_div_iff₀ hr).2 (by linarith))
    rw [he,h1,h2,sub_self,zero_smul]

end ChaosF.Proofs
