module
public import ChaosF.Section6.Proofs.GuardKernel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem probe_path_diff {F : Pred} {N : ℕ} (s : ℝ) (Z Z' : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf D : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hD : 0 ≤ D) (hZ : ∀ i, ‖Z i-Z' i‖ ≤ D)
    (i : Fin N) (t : ℝ) (ht : t ∈ Icc F.α F.θ) :
    ‖F.path s Z i t-F.path s Z' i t‖ ≤ 2*D := by
  have htime : |t-s| ≤ scTau N := abs_le.mpr ⟨by linarith [ht.1,h.mem.2,h.ok.length],by linarith [ht.2,h.mem.1,h.ok.length]⟩
  have ht' : t ∈ Icc 0 T := ⟨h.ok.start.trans ht.1,by rw [←h.time]; exact ht.2.trans h.ok.stop⟩
  have hs' : s ∈ Icc 0 T := ⟨h.ok.start.trans h.mem.1,by rw [←h.time]; exact h.mem.2.trans h.ok.stop⟩
  have hh := nc_phase_propagation T pad Cf cf F.E h.env h.time s t hs' ht' (Z i) (Z' i)
  refine hh.trans ?_
  have he := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime (by positivity : 0 ≤ max 1 Cf))).trans hexp
  exact (mul_le_mul (hZ i) he (by positivity) hD).trans_eq (by ring)

theorem probe_rel_diff {F : Pred} {N : ℕ} (s : ℝ) (Z Z' : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf D : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hD : 0 ≤ D) (hZ : ∀ i, ‖Z i-Z' i‖ ≤ D)
    (i k : Fin N) (t : ℝ) (ht : t ∈ Icc F.α F.θ) :
    ‖(F.rel s Z i k t).1-(F.rel s Z' i k t).1‖ ≤ 4*D := by
  have hp (i : Fin N) := (norm_fst_le (F.path s Z i t-F.path s Z' i t)).trans (probe_path_diff s Z Z' P Bs T pad Cf cf D h hexp hD hZ i t ht)
  simp only [Prod.fst_sub] at hp
  change ‖((F.path s Z i t).1-(F.path s Z k t).1)-((F.path s Z' i t).1-(F.path s Z' k t).1)‖ ≤ _
  rw [show ((F.path s Z i t).1-(F.path s Z k t).1)-((F.path s Z' i t).1-(F.path s Z' k t).1)=
    ((F.path s Z i t).1-(F.path s Z' i t).1)-((F.path s Z k t).1-(F.path s Z' k t).1) by abel]
  exact (norm_sub_le _ _).trans (by linarith [hp i,hp k])

theorem probe_position_drift {F : Pred} {N : ℕ} (s : ℝ) (Z Z' : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf D : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hD : 0 ≤ D) (hZ : ∀ i, ‖Z i-Z' i‖ ≤ D)
    (i : Fin N) (t : ℝ) (ht : t ∈ Icc s F.θ) :
    ‖((F.path s Z i t).1-(F.path s Z' i t).1)-((Z i).1-(Z' i).1)‖ ≤ 2*D*scTau N := by
  have hδ : 0 ≤ t-s := sub_nonneg.mpr ht.1
  have htime : t-s ≤ scTau N := by linarith [h.mem.1,ht.2,h.ok.length]
  have hpad := h.env.data.pad_pos
  have hs' : s ∈ paddedWindow F.E.T pad := ⟨by linarith [h.mem.1,h.ok.start],by linarith [h.mem.2,h.ok.stop]⟩
  have hW (u : ℝ) (hu : u ∈ Icc s (s+(t-s))) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.mem.1,h.ok.start,hu.1],by linarith [hu.2,ht.2,h.ok.stop]⟩
  have hF (u : ℝ) (hu : u ∈ Icc s (s+(t-s))) (x y : Pos) :
      ‖E F.E.f u x-E F.E.f u y‖ ≤ Cf*‖x-y‖ := sp_E_lip F.E.T pad Cf cf F.E.f h.env.data _ (hW u hu) x y
  have h0 : ‖F.E.φ s s (Z i)-F.E.φ s s (Z' i)‖ ≤ D := by rw [h.env.flow.self s hs',h.env.flow.self s hs']; exact hZ i
  have hh := (sp_drift Cf (t-s) D s (fun u => F.E.φ u s (Z i)) (fun u => F.E.φ u s (Z' i)) (E F.E.f)
    hδ (fun u hu => h.env.flow.deriv s hs' u (hW u hu) _) (fun u hu => h.env.flow.deriv s hs' u (hW u hu) _) hF h0 t ⟨ht.1,by linarith⟩).1
  rw [h.env.flow.self s hs',h.env.flow.self s hs'] at hh
  have he := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime (by positivity : 0 ≤ max 1 Cf))).trans hexp
  exact hh.trans (mul_le_mul ((mul_le_mul_of_nonneg_left he hD).trans_eq (mul_comm D 2)) htime hδ (by positivity))

theorem probe_cube_scalar (R a b : ℝ) (hR : 0 < R) (ha : R ≤ a) (hb : R ≤ b) (hab : a ≤ 9*b) :
    |(b^3)⁻¹-(a^3)⁻¹| ≤ 91*|a-b| /R*(a^3)⁻¹ := by
  have ha0 := hR.trans_le ha
  have hb0 := hR.trans_le hb
  have he : (b^3)⁻¹-(a^3)⁻¹=(a-b)*(a^2+a*b+b^2)/(a^3*b^3) := by field_simp; ring
  have hpoly : 0 ≤ a^2+a*b+b^2 := by positivity
  have hpoly' : a^2+a*b+b^2 ≤ 91*b^2 := by
    have h2 := pow_le_pow_left₀ ha0.le hab 2
    have h3 := mul_le_mul_of_nonneg_right hab hb0.le
    nlinarith
  rw [he,abs_div,abs_mul,abs_of_nonneg hpoly,abs_of_nonneg (by positivity : 0 ≤ a^3*b^3)]
  have hb3 : 0 < b^3 := by positivity
  calc
    _  ≤  |a-b| *(91*b^2)/(a^3*b^3) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly' (abs_nonneg _)) (by positivity)
    _ = 91*|a-b| /b*(a^3)⁻¹ := by field_simp
    _  ≤  _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hR hb) (by positivity)

theorem probe_cube_difference (R : ℝ) (hR : 0 < R) (x X : Pos) (hx : ‖x-X‖ ≤ 8*R) :
    |((R+‖x‖)^3)⁻¹-((R+‖X‖)^3)⁻¹| ≤ 91*‖x-X‖/R*((R+‖X‖)^3)⁻¹ := by
  have ha : R ≤ R+‖X‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hb : R ≤ R+‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hnorm := norm_sub_le x (x-X)
  rw [sub_sub_cancel] at hnorm
  have hab : R+‖X‖ ≤ 9*(R+‖x‖) := by linarith [norm_nonneg x]
  refine (probe_cube_scalar R (R+‖X‖) (R+‖x‖) hR ha hb hab).trans ?_
  rw [add_sub_add_left_eq_sub]
  gcongr
  rw [abs_sub_comm]
  exact abs_norm_sub_norm_le _ _

theorem probe_KR_lip {Bs : ℕ → ℝ} {R : ℝ} {KR : Pos → Pos} (h : IsTrunc Bs R KR) (hR : 0 < R)
    (x X : Pos) (hx : ‖x-X‖ ≤ 8*R) :
    ‖KR x-KR X‖ ≤ 729*max 0 (Bs 1)*‖x-X‖*((R+‖X‖)^3)⁻¹ := by
  let S := Metric.closedBall X (8*R)
  have hXS : X ∈ S := by unfold S; simp [Metric.mem_closedBall,dist_self,hR.le]
  have hxS : x ∈ S := by unfold S; rwa [Metric.mem_closedBall,dist_eq_norm]
  have hbound (y : Pos) (hy : y ∈ S) : ‖fderiv ℝ KR y‖ ≤ 729*max 0 (Bs 1)*((R+‖X‖)^3)⁻¹ := by
    have hpos : 0 < R+‖y‖ := by positivity
    have hh := h.bounds 1 y
    rw [norm_iteratedFDeriv_one] at hh
    norm_num at hh
    have hy' : ‖y-X‖ ≤ 8*R := by simpa [S,Metric.mem_closedBall,dist_eq_norm] using hy
    have hnorm := norm_sub_le y (y-X)
    rw [sub_sub_cancel] at hnorm
    have hcomp : R+‖X‖ ≤ 9*(R+‖y‖) := by linarith [norm_nonneg y]
    have hpow := pow_le_pow_left₀ (show 0 ≤ R+‖X‖ by positivity) hcomp 3
    have hinv : ((R+‖y‖)^3)⁻¹ ≤ 729*((R+‖X‖)^3)⁻¹ := by
      rw [←one_div,←one_div,←mul_div_assoc,mul_one]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
    calc
      _  ≤  Bs 1*((R+‖y‖)^3)⁻¹ := hh
      _  ≤  max 0 (Bs 1)*((R+‖y‖)^3)⁻¹ := by gcongr; exact le_max_right _ _
      _  ≤  max 0 (Bs 1)*(729*((R+‖X‖)^3)⁻¹) := mul_le_mul_of_nonneg_left hinv (le_max_left _ _)
      _ = _ := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := KR) (s := S) (fun y hy => h.smooth.differentiable (by simp) y) hbound (convex_closedBall X (8*R)) hXS hxS
  exact hmv.trans_eq (by ring)

end ChaosF.Proofs
