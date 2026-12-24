module

public import RieszChaos.Proofs.PosteriorFisher

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set Filter
open scoped Topology

/-- On the full closed cube, joint measurability passes to a derivative
along any coordinate line. The approximating points always stay inside
the cube, including at boundary points. -/
theorem joint_measurable_coordinate_derivative {Ω : Type*} [MeasurableSpace Ω]
    {ell : ℕ} (d : ℝ) (hd : 0<d) (i : Fin ell) (F G : Euc ell → Ω → ℝ)
    (hF : Measurable (fun p : (cube (0 : Euc ell) d) × Ω => F p.1 p.2))
    (hder : ∀ x∈cube 0 d, ∀ t∈Icc (0:ℝ) 1, ∀ z,
      HasDerivWithinAt (fun r => F (coordLine x d i r) z) (2*d*G (coordLine x d i t) z) (Icc 0 1) t) :
    Measurable (fun p : (cube (0 : Euc ell) d) × Ω => G p.1 p.2) := by
  classical
  let S := cube (0 : Euc ell) d
  let t₀ := fun x : S => ((x: Euc ell) i+d)/(2*d)
  let e := fun x : S => if t₀ x≤1/2 then (1:ℝ) else 0
  let tₙ := fun (n : ℕ) (x : S) => (1-1/((n:ℝ)+1))*t₀ x+(1/((n:ℝ)+1))*e x
  have h₀ (x : S) : t₀ x∈Icc (0:ℝ) 1 := coordLine_t_mem x d hd x.property i
  have he (x : S) : e x∈Icc (0:ℝ) 1 := by dsimp [e]; split <;> norm_num
  have hne (x : S) : e x ≠ t₀ x := by
    dsimp [e]; split <;> linarith
  have hδ (n : ℕ) : (0:ℝ)<1/((n:ℝ)+1) := by positivity
  have hδ' (n : ℕ) : 1/((n:ℝ)+1)≤1 := (div_le_iff₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hn (n : ℕ) (x : S) : tₙ n x∈Icc (0:ℝ) 1 := by
    exact (convex_Icc (0:ℝ) 1) (h₀ x) (he x) (sub_nonneg.mpr (hδ' n)) (hδ n).le (by ring)
  have hneq (n : ℕ) (x : S) : tₙ n x≠t₀ x := by
    have hdiff : tₙ n x-t₀ x = (1/((n:ℝ)+1))*(e x-t₀ x) := by dsimp [tₙ]; ring
    exact sub_ne_zero.mp (hdiff ▸ mul_ne_zero (hδ n).ne' (sub_ne_zero.mpr (hne x)))
  have hlim (x : S) : Tendsto (fun n => tₙ n x) atTop (𝓝[Icc (0:ℝ) 1 \ {t₀ x}] (t₀ x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have H : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h := (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub H).mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => t₀ x) atTop (𝓝 (t₀ x)))).add (H.mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => e x) atTop (𝓝 (e x))))
      simpa [tₙ] using h
    · exact Eventually.of_forall (fun n => ⟨hn n x, hneq n x⟩)
  let D := fun (n : ℕ) (p : S × Ω) =>
    (F (coordLine p.1 d i (tₙ n p.1)) p.2-F p.1 p.2)/(tₙ n p.1-t₀ p.1)/(2*d)
  have hm₀ : Measurable t₀ := by dsimp [t₀]; fun_prop
  have hme : Measurable e := by dsimp [e]; exact Measurable.ite (measurableSet_le hm₀ measurable_const) measurable_const measurable_const
  have hmₙ (n : ℕ) : Measurable (tₙ n) := by dsimp [tₙ]; fun_prop
  have hD (n : ℕ) : Measurable (D n) := by
    have hmap : Measurable (fun p : S × Ω => ((⟨coordLine p.1 d i (tₙ n p.1),
      coordLine_mem p.1 d hd p.1.property i _ (hn n p.1)⟩ : S),p.2)) := by
      apply Measurable.prodMk
      · apply Measurable.subtype_mk
        dsimp [coordLine]; fun_prop
      · fun_prop
    exact (((hF.comp hmap).sub hF).div ((hmₙ n).comp measurable_fst |>.sub (hm₀.comp measurable_fst))).div_const _
  apply measurable_of_tendsto_metrizable hD
  apply tendsto_pi_nhds.mpr
  intro p
  have H := (hasDerivWithinAt_iff_tendsto_slope.mp (hder p.1 p.1.property (t₀ p.1) (h₀ p.1) p.2)).comp (hlim p.1)
  rw [coordLine_at _ d hd i] at H
  have H' := H.div_const (2*d)
  have heq : (2*d*G p.1 p.2)/(2*d)=G p.1 p.2 := by field_simp
  rw [heq] at H'
  have he : coordLine (p.1:Euc ell) d i (t₀ p.1)=p.1 := coordLine_at _ d hd i
  simpa [slope_def_field,D,he] using H'

theorem joint_score_measurable {Ω : Type*} [MeasurableSpace Ω] {ell : ℕ}
    (d : ℝ) (hd : 0<d) (F : Euc ell → Ω → ℝ)
    (hF : Measurable (fun p : (cube (0 : Euc ell) d) × Ω => F p.1 p.2))
    (hDiff : ∀ z, ContDiffOn ℝ 3 (fun x => F x z) (cube 0 d))
    (i : Fin ell) :
    Measurable (fun p : (cube (0 : Euc ell) d) × Ω =>
      scoreCoord (cube 0 d) (fun x => F x p.2) p.1 i) :=
  joint_measurable_coordinate_derivative d hd i F (fun x z => scoreCoord (cube 0 d) (fun x => F x z) x i) hF
    (fun x hx t ht z => coordLine_score_derivative d hd x hx i _ (hDiff z) t ht)

theorem joint_hessian_measurable {Ω : Type*} [MeasurableSpace Ω] {ell : ℕ}
    (d : ℝ) (hd : 0<d) (F : Euc ell → Ω → ℝ)
    (hF : Measurable (fun p : (cube (0 : Euc ell) d) × Ω => F p.1 p.2))
    (hDiff : ∀ z, ContDiffOn ℝ 3 (fun x => F x z) (cube 0 d))
    (i j : Fin ell) :
    Measurable (fun p : (cube (0 : Euc ell) d) × Ω =>
      hessCoord (cube 0 d) (fun x => F x p.2) p.1 i j) :=
  joint_measurable_coordinate_derivative d hd i (fun x z => scoreCoord (cube 0 d) (fun x => F x z) x j) (fun x z => hessCoord (cube 0 d) (fun x => F x z) x i j) (joint_score_measurable d hd F hF hDiff j)
    (fun x hx t ht z => coordLine_hess_derivative d hd x hx i j _ (hDiff z) t ht)

end RieszChaos.Proofs
