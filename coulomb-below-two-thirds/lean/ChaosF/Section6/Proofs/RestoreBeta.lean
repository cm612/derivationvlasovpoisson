module

public import ChaosF.Section6.Proofs.ProbeStabilityIntegrals

@[expose] public section
namespace ChaosF.S6

open Set MeasureTheory ChaosF.Proofs
set_option backward.isDefEq.respectTransparency false

/-- The two shifted inverse-cubic rows can both be compared to the
same coarse row, even at different choices of the other offsets. -/
theorem restore_cube_majorant (R : ℝ) (hR : 0 < R) (x y z : Pos)
    (hx : ‖x-z‖ ≤ 4*R) (hy : ‖y-z‖ ≤ 4*R) :
    |((R+‖x‖)^3)⁻¹-((R+‖y‖)^3)⁻¹| ≤ 728*((R+‖z‖)^3)⁻¹ := by
  let f (x : Pos) := ((R+‖x‖)^3)⁻¹
  have hb : 0 ≤ f z := by unfold f; positivity
  have hh (w : Pos) (hw : ‖w-z‖ ≤ 4*R) : |f w-f z| ≤ 364*f z := by
    refine (probe_cube_difference R hR w z (hw.trans (by linarith))).trans ?_
    change 91*‖w-z‖/R*f z ≤ _
    calc
      _ ≤ (91*(4*R)/R)*f z := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) hR.le) hb
      _ = _ := by field_simp
                     <;> ring
  change |f x - f y| ≤ _
  have htri := abs_sub_le (f x) (f z) (f y)
  rw [abs_sub_comm (f z) (f y)] at htri
  exact htri.trans ((add_le_add (hh x hx) (hh y hy)).trans_eq (by unfold f; ring))

theorem restore_beta_majorant {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ ξ' : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (hξ' : ∀ l, ‖ξ' l‖ ≤ 1) (i j : Fin N)
    (U : Finset (Fin N)) (hi : ξ i = ξ' i) (hU : ∀ k ∉ U, ξ k = ξ' k)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) :
    |F.beta s (shift Zh ξ) i j - F.beta s (shift Zh ξ') i j| ≤
      728 * ∑ k ∈ U, F.Bw s Zh (Icc F.α F.θ) i k := by
  classical
  let Z := shift Zh ξ
  let Z' := shift Zh ξ'
  let I := (Finset.univ.erase i).erase j
  let R := scRf N
  let q := charge N * scTau N
  let b (Z₀ : Config N) (k : Fin N) (u : ℝ) := ((R+‖(F.rel s Z₀ i k u).1‖)^3)⁻¹
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hb (Z₀ : Config N) (k : Fin N) : IntegrableOn (b Z₀ k) (Icc F.α F.θ) :=
    guard_B_int s Z₀ P Bs T pad Cf cf h i k hR
  have hb₀ (Z₀ : Config N) (k : Fin N) (u : ℝ) : 0 ≤ b Z₀ k u := by unfold b R; positivity
  have hs : Icc s F.θ ⊆ Icc F.α F.θ := Icc_subset_Icc h.mem.1 le_rfl
  have hr : Z i = Z' i := by simp [Z,Z',shift,hi]
  have heq (k : Fin N) (hk : k ∉ U) (u : ℝ) : b Z k u = b Z' k u := by
    have hk' : Z k = Z' k := by simp [Z,Z',shift,hU k hk]
    simp only [b,Pred.rel,Pred.path,hr,hk']
  have hpt (k : Fin N) (u : ℝ) (hu : u ∈ Icc F.α F.θ) : |b Z k u-b Z' k u| ≤ 728*b Zh k u :=
    restore_cube_majorant R hR _ _ _
      ((norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i k u hu))
      ((norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ' hξ' i k u hu))
  let d (k : Fin N) := ∫ u in s..F.θ, b Z k u
  let d' (k : Fin N) := ∫ u in s..F.θ, b Z' k u
  have hd (k : Fin N) : |d k - d' k| ≤ 728 * ∫ u in Icc F.α F.θ, b Zh k u := by
    unfold d d'
    simp only [intervalIntegral.integral_of_le h.mem.2,←integral_Icc_eq_integral_Ioc]
    have hA := (hb Z k).mono_set hs
    have hB := (hb Z' k).mono_set hs
    have hC : IntegrableOn (fun u => 728*b Zh k u) (Icc F.α F.θ) := (hb Zh k).const_mul 728
    rw [←integral_sub hA hB]
    calc
      _ ≤ ∫ u in Icc s F.θ, |b Z k u-b Z' k u| := by
        rw [←Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ u in Icc s F.θ, 728*b Zh k u :=
        setIntegral_mono_on (hA.sub hB).abs (hC.mono_set hs)
          measurableSet_Icc (fun u hu => hpt k u (hs hu))
      _ ≤ ∫ u in Icc F.α F.θ, 728*b Zh k u :=
        setIntegral_mono_set hC (ae_of_all _ fun u => mul_nonneg (by norm_num) (hb₀ Zh k u))
          (ae_of_all _ fun _ hu => hs hu)
      _ = _ := integral_const_mul _ _
  change |(∑ k ∈ I,q*d k)-(∑ k ∈ I,q*d' k)| ≤ _
  rw [←Finset.sum_sub_distrib]
  have hh : ∑ k ∈ I, (q*d k-q*d' k) = ∑ k ∈ I.filter (· ∈ U), (q*d k-q*d' k) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k ∈ U
    · simp [hk]
    · have hh : d k = d' k := intervalIntegral.integral_congr fun u _ => heq k hk u
      simp [hk,hh]
  rw [hh]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ I.filter (· ∈ U), 728*F.Bw s Zh (Icc F.α F.θ) i k := by
      apply Finset.sum_le_sum
      intro k _
      rw [←mul_sub,abs_mul,abs_of_nonneg hq]
      exact (mul_le_mul_of_nonneg_left (hd k) hq).trans_eq (by unfold q b R Pred.Bw; ring)
    _ ≤ ∑ k ∈ U, 728*F.Bw s Zh (Icc F.α F.θ) i k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.mp hk).2)
      intro k _ _
      change 0 ≤ 728*(q*∫ u in Icc F.α F.θ,b Zh k u)
      exact mul_nonneg (by norm_num) (mul_nonneg hq (setIntegral_nonneg measurableSet_Icc fun u _ => hb₀ Zh k u))
    _ = _ := (Finset.mul_sum ..).symm

end ChaosF.S6
