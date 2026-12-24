module

public import RieszChaos.Proofs.CubeQuadratic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.DimOne
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace RieszChaos.Proofs

/-- Differentiating constant mass on a closed convex interval; no extension
outside the interval is necessary. The derivative slices are measurable by
difference quotients. -/
theorem constant_mass_derivative {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Set ℝ) (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (F F' : ℝ → Ω → ℝ) (C : ℝ) (bound : Ω → ℝ)
    (hbound : Integrable bound μ)
    (hF : ∀ x ∈ s, Measurable (F x))
    (hInt : ∀ x ∈ s, Integrable (F x) μ)
    (hMass : ∀ x ∈ s, (∫ z, F x z ∂μ)=C)
    (hder : ∀ x ∈ s, ∀ z, HasDerivWithinAt (fun r => F r z) (F' x z) s x)
    (hderB : ∀ x ∈ s, ∀ z, ‖F' x z‖≤bound z)
    (x : ℝ) (hx : x∈s) :
    Measurable (F' x) ∧ Integrable (F' x) μ ∧ (∫ z, F' x z ∂μ)=0 := by
  classical
  let L := 𝓝[s \ {x}] x
  have hne : NeBot L := by
    have h := (hu x hx).accPt
    simpa [L,AccPt,nhdsWithin,sdiff_eq,inf_assoc,inf_comm,inf_left_comm] using h
  let D := fun y z => if y∈s then (F y z-F x z)/(y-x) else 0
  have hD (y : ℝ) : Measurable (D y) := by
    by_cases hy : y∈s
    · simpa [D,hy] using ((hF y hy).sub (hF x hx)).div_const (y-x)
    · simp [D,hy]
  have hevent : ∀ᶠ y in L, y∈s ∧ y≠x := by
    filter_upwards [show s \ {x} ∈ L from self_mem_nhdsWithin] with y hy
    exact ⟨hy.1,by simpa using hy.2⟩
  have hlim (z : Ω) : Tendsto (fun y => D y z) L (𝓝 (F' x z)) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (hder x hx z)
    apply h.congr'
    filter_upwards [hevent] with y hy
    simp [D,hy.1,slope_def_field]
  have hm : Measurable (F' x) :=
    measurable_of_tendsto_metrizable' L hD (tendsto_pi_nhds.mpr hlim)
  have hI : Integrable (F' x) μ :=
    hbound.mono' hm.aestronglyMeasurable (ae_of_all _ (hderB x hx))
  have hDb : ∀ᶠ y in L, ∀ᵐ z ∂μ, ‖D y z‖≤bound z := by
    filter_upwards [hevent] with y hy
    apply ae_of_all
    intro z
    have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => hder r hr z) (fun r hr => hderB r hr z) hx hy.1
    simp only [D,hy.1,if_true,norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hy.2))).mpr h
  have hint := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall (fun y => (hD y).aestronglyMeasurable))
    hDb hbound (ae_of_all _ hlim)
  have hz : (fun y => ∫ z, D y z ∂μ) =ᶠ[L] fun _ => 0 := by
    filter_upwards [hevent] with y hy
    simp only [D,hy.1,if_true]
    rw [integral_div,integral_sub (hInt y hy.1) (hInt x hx),hMass y hy.1,hMass x hx,sub_self,zero_div]
  have hc : Tendsto (fun _ : ℝ => (0:ℝ)) L (𝓝 (∫ z, F' x z ∂μ)) :=
    hint.congr' hz
  exact ⟨hm,hI,(tendsto_nhds_unique hc tendsto_const_nhds)⟩


theorem density_dominated {Ω : Type*} (g : ℝ → Ω → ℝ) (p : ℝ → Ω → ℝ)
    (A : ℝ) (hA : 0≤A)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, |p t z|≤A)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, 0<g t z)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ z,
      HasDerivWithinAt (fun r => Real.log (g r z)) (p t z) (Icc 0 1) t)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (z : Ω) :
    g t z ≤ Real.exp A * g 0 z := by
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => hd r hr z) (fun r hr => by rw [Real.norm_eq_abs]; exact hp r hr z)
    (by norm_num : (0:ℝ)∈Icc 0 1) ht
  rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at h
  have h' : Real.log (g t z) ≤ A+Real.log (g 0 z) := by
    have h1 := le_abs_self (Real.log (g t z)-Real.log (g 0 z))
    have h2 := mul_le_mul_of_nonneg_left ht.2 hA
    linarith
  have := Real.exp_le_exp.mpr h'
  rw [Real.exp_add,Real.exp_log (hg t ht z),Real.exp_log (hg 0 (by norm_num) z)] at this
  exact this

theorem density_derivative {Ω : Type*} (g p : ℝ → Ω → ℝ)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, 0<g t z)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ z,
      HasDerivWithinAt (fun r => Real.log (g r z)) (p t z) (Icc 0 1) t)
    (r : ℝ) (hr : r∈Icc (0:ℝ) 1) (z : Ω) :
    HasDerivWithinAt (fun r => g r z) (p r z*g r z) (Icc 0 1) r := by
  have H := (hd r hr z).exp
  rw [Real.exp_log (hg r hr z),mul_comm] at H
  exact H.congr (fun y hy => (Real.exp_log (hg y hy z)).symm) (Real.exp_log (hg r hr z)).symm

theorem density_score_centring {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (g p : ℝ → Ω → ℝ)
    (A : ℝ) (hA : 0≤A)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, 0<g t z)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, Measurable (g t))
    (hI : ∀ t ∈ Icc (0:ℝ) 1, Integrable (g t) μ)
    (hMass : ∀ t ∈ Icc (0:ℝ) 1, (∫ z, g t z ∂μ)=1)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, |p t z|≤A)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ z,
      HasDerivWithinAt (fun r => Real.log (g r z)) (p t z) (Icc 0 1) t)
    (t : ℝ) (ht : t∈ Icc (0:ℝ) 1) :
    Measurable (p t) ∧ (∫ z, p t z*g t z ∂μ)=0 := by
  let b := fun z => (A*Real.exp A)*g 0 z
  have hbI : Integrable b μ := (hI 0 (by norm_num)).const_mul _
  have hb (r : ℝ) (hr : r∈Icc (0:ℝ) 1) (z : Ω) : ‖p r z*g r z‖ ≤ b z := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hg r hr z)]
    dsimp [b]
    calc
      _ ≤ A*(Real.exp A*g 0 z) := mul_le_mul (hp r hr z) (density_dominated g p A hA hp hg hd r hr z) (hg r hr z).le hA
      _ = _ := by ring
  obtain ⟨hM,_,hzero⟩ := constant_mass_derivative μ (Icc 0 1) (convex_Icc _ _)
    (uniqueDiffOn_Icc (by norm_num)) g (fun r z => p r z*g r z) 1 b hbI hm hI hMass
      (density_derivative g p hg hd) hb t ht
  refine ⟨?_,hzero⟩
  have h' := hM.div (hm t ht)
  convert h' using 1
  ext z
  exact (mul_div_cancel_right₀ _ (hg t ht z).ne').symm

theorem density_mixed_centring {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (g p q dq : ℝ → Ω → ℝ)
    (A B E : ℝ) (hA : 0≤A) (hB : 0≤B) (hE : 0≤E)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, 0<g t z)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, Measurable (g t))
    (hI : ∀ t ∈ Icc (0:ℝ) 1, Integrable (g t) μ)
    (hMass : ∀ t ∈ Icc (0:ℝ) 1, (∫ z, g t z ∂μ)=1)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, |p t z|≤A)
    (hq : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, |q t z|≤B)
    (hdq : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, |dq t z|≤E)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ z,
      HasDerivWithinAt (fun r => Real.log (g r z)) (p t z) (Icc 0 1) t)
    (hqm : ∀ t ∈ Icc (0:ℝ) 1, Measurable (q t))
    (hqc : ∀ t ∈ Icc (0:ℝ) 1, (∫ z, q t z*g t z ∂μ)=0)
    (hqder : ∀ t ∈ Icc (0:ℝ) 1, ∀ z,
      HasDerivWithinAt (fun r => q r z) (dq t z) (Icc 0 1) t)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    Measurable (dq t) ∧ (∫ z, dq t z*g t z ∂μ)= -(∫ z, q t z*p t z*g t z ∂μ) := by
  let F := fun r z => q r z*g r z
  let F' := fun r z => (dq r z + q r z*p r z)*g r z
  have hFder (r : ℝ) (hr : r∈Icc (0:ℝ) 1) (z : Ω) :
      HasDerivWithinAt (fun r => F r z) (F' r z) (Icc 0 1) r := by
    convert (hqder r hr z).mul (density_derivative g p hg hd r hr z) using 1 <;> dsimp [F,F'] <;> ring
  have hFI (r : ℝ) (hr : r∈Icc (0:ℝ) 1) : Integrable (F r) μ := by
    apply ((hI r hr).const_mul B).mono' ((hqm r hr).mul (hm r hr)).aestronglyMeasurable
    apply ae_of_all
    intro z
    change |q r z*g r z| ≤ B*g r z
    rw [abs_mul,abs_of_pos (hg r hr z)]
    exact mul_le_mul_of_nonneg_right (hq r hr z) (hg r hr z).le
  let b := fun z => ((E+B*A)*Real.exp A)*g 0 z
  have hbI : Integrable b μ := (hI 0 (by norm_num)).const_mul _
  have hb (r : ℝ) (hr : r∈Icc (0:ℝ) 1) (z : Ω) : ‖F' r z‖≤b z := by
    simp only [F',b,Real.norm_eq_abs,abs_mul,abs_of_pos (hg r hr z)]
    calc
      _ ≤ (|dq r z|+|q r z*p r z|)*g r z := mul_le_mul_of_nonneg_right (abs_add_le _ _) (hg r hr z).le
      _ ≤ (E+B*A)*(Real.exp A*g 0 z) := by
        rw [abs_mul]
        exact mul_le_mul (add_le_add (hdq r hr z) (mul_le_mul (hq r hr z) (hp r hr z) (abs_nonneg _) hB))
          (density_dominated g p A hA hp hg hd r hr z) (hg r hr z).le (by positivity)
      _ = _ := by ring
  obtain ⟨hM,hFint,hzero⟩ := constant_mass_derivative μ (Icc 0 1) (convex_Icc _ _)
    (uniqueDiffOn_Icc (by norm_num)) F F' 0 b hbI (fun r hr => (hqm r hr).mul (hm r hr))
    hFI hqc hFder hb t ht
  have hpm : Measurable (p t) := (density_score_centring μ g p A hA hg hm hI hMass hp hd t ht).1
  have hdqm : Measurable (dq t) := by
    have H := (hM.div (hm t ht)).sub ((hqm t ht).mul hpm)
    convert H using 1
    ext z
    change dq t z = ((dq t z+q t z*p t z)*g t z)/g t z-q t z*p t z
    rw [mul_div_cancel_right₀ _ (hg t ht z).ne']; ring
  have hcross : Integrable (fun z => q t z*p t z*g t z) μ := by
    apply ((hI t ht).const_mul (B*A)).mono' (((hqm t ht).mul hpm).mul (hm t ht)).aestronglyMeasurable
    apply ae_of_all
    intro z
    change |q t z*p t z*g t z| ≤ B*A*g t z
    rw [abs_mul,abs_mul,abs_of_pos (hg t ht z)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hq t ht z) (hp t ht z) (abs_nonneg _) hB) (hg t ht z).le
  have hdqI : Integrable (fun z => dq t z*g t z) μ := by
    apply ((hI t ht).const_mul E).mono' (hdqm.mul (hm t ht)).aestronglyMeasurable
    apply ae_of_all
    intro z
    change |dq t z*g t z| ≤ E*g t z
    rw [abs_mul,abs_of_pos (hg t ht z)]
    exact mul_le_mul_of_nonneg_right (hdq t ht z) (hg t ht z).le
  have he : F' t = fun z => dq t z*g t z+q t z*p t z*g t z := by funext z; dsimp [F']; ring
  rw [he,integral_add hdqI hcross] at hzero
  exact ⟨hdqm,eq_neg_of_add_eq_zero_left hzero⟩


noncomputable def coordLine {ell : ℕ} (x : Euc ell) (d : ℝ) (i : Fin ell) (t : ℝ) : Euc ell :=
  x + (-d+2*d*t-x i) • EuclideanSpace.single i 1

theorem coordLine_mem {ell : ℕ} (x : Euc ell) (d : ℝ) (hd : 0<d)
    (hx : x∈cube 0 d) (i : Fin ell) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    coordLine x d i t ∈ cube 0 d := by
  intro j
  change |x j + (-d+2*d*t-x i)*(EuclideanSpace.single i (1:ℝ) : Euc ell) j-0|≤d
  by_cases h : j=i
  · subst j
    simp only [PiLp.single_apply,eq_self,ite_true,mul_one,sub_zero]
    rw [show x i + (-d+2*d*t-x i) = -d+2*d*t by ring]
    exact abs_le.mpr ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩
  · simpa [PiLp.single_apply,h,Ne.symm h] using hx j

theorem coordLine_at {ell : ℕ} (x : Euc ell) (d : ℝ) (hd : 0<d)
    (i : Fin ell) : coordLine x d i ((x i+d)/(2*d))=x := by
  unfold coordLine
  have h : -d+2*d*((x i+d)/(2*d))-x i=0 := by field_simp; ring
  rw [h,zero_smul,add_zero]

theorem coordLine_t_mem {ell : ℕ} (x : Euc ell) (d : ℝ) (hd : 0<d)
    (hx : x∈cube 0 d) (i : Fin ell) : (x i+d)/(2*d)∈Icc (0:ℝ) 1 := by
  have h : |x i|≤d := by simpa using hx i
  have hh := abs_le.mp h
  exact ⟨div_nonneg (by linarith) (by positivity),(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem coordLine_derivative {ell : ℕ} (x : Euc ell) (d : ℝ) (i : Fin ell)
    (t : ℝ) :
    HasDerivAt (coordLine x d i) ((2*d) • (EuclideanSpace.single i 1 : Euc ell)) t := by
  have h := ((hasDerivAt_id t).const_mul (2*d)).const_add (-d)
  have h' := h.sub_const (x i)
  have H := (h'.smul_const (EuclideanSpace.single i 1 : Euc ell)).const_add x
  convert H using 1
  · rfl
  · rw [mul_one]

noncomputable def scoreCoord {ell : ℕ} (s : Set (Euc ell)) (l : Euc ell → ℝ)
    (x : Euc ell) (i : Fin ell) : ℝ :=
  fderivWithin ℝ l s x (EuclideanSpace.single i 1)

noncomputable def hessCoord {ell : ℕ} (s : Set (Euc ell)) (l : Euc ell → ℝ)
    (x : Euc ell) (i j : Fin ell) : ℝ :=
  iteratedFDerivWithin ℝ 2 l s x (fun r => EuclideanSpace.single (if r=0 then i else j) 1)

set_option backward.isDefEq.respectTransparency false in
theorem coordLine_score_derivative {ell : ℕ} (d : ℝ) (hd : 0<d) (x : Euc ell)
    (hx : x∈cube 0 d) (i : Fin ell) (l : Euc ell → ℝ)
    (hl : ContDiffOn ℝ 3 l (cube 0 d)) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun t => l (coordLine x d i t))
      ((2*d)*scoreCoord (cube 0 d) l (coordLine x d i t) i) (Icc 0 1) t := by
  have h := (hl.differentiableOn (by norm_num) _ (coordLine_mem x d hd hx i t ht)).hasFDerivWithinAt
  have H := h.comp_hasDerivWithinAt t (coordLine_derivative x d i t).hasDerivWithinAt
    (fun r hr => coordLine_mem x d hd hx i r hr)
  convert H using 1
  all_goals first | rfl | (rw [map_smul]; rfl)

set_option backward.isDefEq.respectTransparency false in
theorem coordLine_hess_derivative {ell : ℕ} (d : ℝ) (hd : 0<d) (x : Euc ell)
    (hx : x∈cube 0 d) (i j : Fin ell) (l : Euc ell → ℝ)
    (hl : ContDiffOn ℝ 3 l (cube 0 d)) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun t => scoreCoord (cube 0 d) l (coordLine x d i t) j)
      ((2*d)*hessCoord (cube 0 d) l (coordLine x d i t) i j) (Icc 0 1) t := by
  let S := cube (0 : Euc ell) d
  let y := coordLine x d i t
  have hy : y ∈ S := coordLine_mem x d hd hx i t ht
  have hu := cube_uniqueDiff (0 : Euc ell) d hd
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Euc ell) ℝ (fun _ => EuclideanSpace.single j 1)
  have H := (hl.ftaylorSeriesWithin hu).fderivWithin 1 (by norm_num) y hy
  have h := ev.hasFDerivAt.comp_hasFDerivWithinAt y H
  have h' := h.comp_hasDerivWithinAt t (coordLine_derivative x d i t).hasDerivWithinAt
    (fun r hr => coordLine_mem x d hd hx i r hr)
  have hh : (ev ∘L ContinuousMultilinearMap.curryLeft (ftaylorSeriesWithin ℝ l S y 2))
    ((2*d) • (EuclideanSpace.single i 1 : Euc ell)) = (2*d)*hessCoord S l y i j := by
    rw [map_smul,smul_eq_mul]
    congr 1
  rw [hh] at h'
  apply h'.congr
  · intro r hr
    change scoreCoord S l (coordLine x d i r) j = iteratedFDerivWithin ℝ 1 l S (coordLine x d i r) (fun _ => EuclideanSpace.single j 1)
    rw [iteratedFDerivWithin_one_apply (hu _ (coordLine_mem x d hd hx i r hr))]
    rfl
  · change scoreCoord S l y j = iteratedFDerivWithin ℝ 1 l S y (fun _ => EuclideanSpace.single j 1)
    rw [iteratedFDerivWithin_one_apply (hu _ hy)]
    rfl


theorem score_integral_centring {Ω : Type*} [MeasurableSpace Ω] {ell : ℕ}
    (μ : Measure Ω) (d : ℝ) (hd : 0<d) (g : Euc ell → Ω → ℝ)
    (A : ℝ) (hA : 0≤A)
    (hg : ∀ x ∈ cube 0 d, ∀ z, 0<g x z)
    (hm : ∀ x ∈ cube 0 d, Measurable (g x))
    (hI : ∀ x ∈ cube 0 d, Integrable (g x) μ)
    (hMass : ∀ x ∈ cube 0 d, (∫ z, g x z ∂μ)=1)
    (hld : ∀ z, ContDiffOn ℝ 3 (fun x => Real.log (g x z)) (cube 0 d))
    (hscore : ∀ x ∈ cube 0 d, ∀ i z, |scoreCoord (cube 0 d) (fun y => Real.log (g y z)) x i|≤A)
    (x : Euc ell) (hx : x∈cube 0 d) (i : Fin ell) :
    Measurable (fun z => scoreCoord (cube 0 d) (fun y => Real.log (g y z)) x i) ∧
      (∫ z, scoreCoord (cube 0 d) (fun y => Real.log (g y z)) x i*g x z ∂μ)=0 := by
  let f := fun t => g (coordLine x d i t)
  let p := fun t z => (2*d)*scoreCoord (cube 0 d) (fun y => Real.log (g y z)) (coordLine x d i t) i
  let t₀ := (x i+d)/(2*d)
  have ht₀ : t₀∈Icc (0:ℝ) 1 := coordLine_t_mem x d hd hx i
  have hpt (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (z : Ω) : |p t z|≤(2*d)*A := by
    dsimp [p]; rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*d)]
    exact mul_le_mul_of_nonneg_left (hscore _ (coordLine_mem x d hd hx i t ht) i z) (by positivity)
  obtain ⟨hpm,hpc⟩ := density_score_centring μ f p (2*d*A) (by positivity)
    (fun t ht => hg _ (coordLine_mem x d hd hx i t ht))
    (fun t ht => hm _ (coordLine_mem x d hd hx i t ht))
    (fun t ht => hI _ (coordLine_mem x d hd hx i t ht))
    (fun t ht => hMass _ (coordLine_mem x d hd hx i t ht)) hpt
    (fun t ht z => coordLine_score_derivative d hd x hx i _ (hld z) t ht) t₀ ht₀
  have he : coordLine x d i t₀=x := coordLine_at x d hd i
  dsimp [p] at hpm
  rw [he] at hpm
  have hmul : Measurable (fun z => (2*d)⁻¹*((2*d)*scoreCoord (cube 0 d)
      (fun y => Real.log (g y z)) x i)) := measurable_const.mul hpm
  have hM : Measurable (fun z => scoreCoord (cube 0 d) (fun y => Real.log (g y z)) x i) := by
    convert hmul using 1
    ext z
    field_simp
  refine ⟨hM,?_⟩
  dsimp [p,f] at hpc
  rw [he] at hpc
  simp_rw [show ∀ z, (2*d)*scoreCoord (cube 0 d) (fun y => Real.log (g y z)) x i*g x z =
      (2*d)*(scoreCoord (cube 0 d) (fun y => Real.log (g y z)) x i*g x z) by intro z; ring,
      integral_const_mul] at hpc
  exact (mul_eq_zero.mp hpc).resolve_left (by positivity : 2*d≠0)

theorem hessian_integral_centring {Ω : Type*} [MeasurableSpace Ω] {ell : ℕ}
    (μ : Measure Ω) (d : ℝ) (hd : 0<d) (g : Euc ell → Ω → ℝ)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hg : ∀ x ∈ cube 0 d, ∀ z, 0<g x z)
    (hm : ∀ x ∈ cube 0 d, Measurable (g x))
    (hI : ∀ x ∈ cube 0 d, Integrable (g x) μ)
    (hMass : ∀ x ∈ cube 0 d, (∫ z, g x z ∂μ)=1)
    (hld : ∀ z, ContDiffOn ℝ 3 (fun x => Real.log (g x z)) (cube 0 d))
    (hscore : ∀ x ∈ cube 0 d, ∀ i z, |scoreCoord (cube 0 d) (fun y => Real.log (g y z)) x i|≤A)
    (hhess : ∀ x ∈ cube 0 d, ∀ i j z, |hessCoord (cube 0 d) (fun y => Real.log (g y z)) x i j|≤B)
    (x : Euc ell) (hx : x∈cube 0 d) (i j : Fin ell) :
    Measurable (fun z => hessCoord (cube 0 d) (fun y => Real.log (g y z)) x i j) ∧
      (∫ z, hessCoord (cube 0 d) (fun y => Real.log (g y z)) x i j*g x z ∂μ)=
      -(∫ z, scoreCoord (cube 0 d) (fun y => Real.log (g y z)) x i*
        scoreCoord (cube 0 d) (fun y => Real.log (g y z)) x j*g x z ∂μ) := by
  let f := fun t => g (coordLine x d i t)
  let p := fun t z => (2*d)*scoreCoord (cube 0 d) (fun y => Real.log (g y z)) (coordLine x d i t) i
  let q := fun t z => scoreCoord (cube 0 d) (fun y => Real.log (g y z)) (coordLine x d i t) j
  let dq := fun t z => (2*d)*hessCoord (cube 0 d) (fun y => Real.log (g y z)) (coordLine x d i t) i j
  let t₀ := (x i+d)/(2*d)
  have ht₀ : t₀∈Icc (0:ℝ) 1 := coordLine_t_mem x d hd hx i
  have hpt (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (z : Ω) : |p t z|≤(2*d)*A := by
    dsimp [p]; rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*d)]
    exact mul_le_mul_of_nonneg_left (hscore _ (coordLine_mem x d hd hx i t ht) i z) (by positivity)
  have hdqt (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (z : Ω) : |dq t z|≤(2*d)*B := by
    dsimp [dq]; rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*d)]
    exact mul_le_mul_of_nonneg_left (hhess _ (coordLine_mem x d hd hx i t ht) i j z) (by positivity)
  have hq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      Measurable (q t) ∧ (∫ z, q t z*f t z ∂μ)=0 :=
    score_integral_centring μ d hd g A hA hg hm hI hMass hld hscore _ (coordLine_mem x d hd hx i t ht) j
  obtain ⟨hM,hc⟩ := density_mixed_centring μ f p q dq (2*d*A) A (2*d*B)
    (by positivity) hA (by positivity)
    (fun t ht => hg _ (coordLine_mem x d hd hx i t ht))
    (fun t ht => hm _ (coordLine_mem x d hd hx i t ht))
    (fun t ht => hI _ (coordLine_mem x d hd hx i t ht))
    (fun t ht => hMass _ (coordLine_mem x d hd hx i t ht)) hpt
    (fun t ht => hscore _ (coordLine_mem x d hd hx i t ht) j) hdqt
    (fun t ht z => coordLine_score_derivative d hd x hx i _ (hld z) t ht)
    (fun t ht => (hq t ht).1) (fun t ht => (hq t ht).2)
    (fun t ht z => coordLine_hess_derivative d hd x hx i j _ (hld z) t ht) t₀ ht₀
  have he : coordLine x d i t₀=x := coordLine_at x d hd i
  dsimp [dq] at hM
  rw [he] at hM
  have hm' : Measurable (fun z => (2*d)⁻¹*((2*d)*hessCoord (cube 0 d)
      (fun y => Real.log (g y z)) x i j)) := measurable_const.mul hM
  refine ⟨?_,?_⟩
  · convert hm' using 1
    ext z
    field_simp
  · dsimp [dq,p,q,f] at hc
    rw [he] at hc
    simp_rw [show ∀ z, scoreCoord (cube 0 d) (fun y => Real.log (g y z)) x j *
      ((2*d)*scoreCoord (cube 0 d) (fun y => Real.log (g y z)) x i)*g x z =
      (2*d)*(scoreCoord (cube 0 d) (fun y => Real.log (g y z)) x i *
      scoreCoord (cube 0 d) (fun y => Real.log (g y z)) x j*g x z) by intro z; ring,
      show ∀ z, (2*d)*hessCoord (cube 0 d) (fun y => Real.log (g y z)) x i j*g x z =
      (2*d)*(hessCoord (cube 0 d) (fun y => Real.log (g y z)) x i j*g x z) by intro z; ring,
      integral_const_mul] at hc
    apply mul_left_cancel₀ (show 2*d≠0 by positivity)
    rw [mul_neg]
    exact hc

end RieszChaos.Proofs
