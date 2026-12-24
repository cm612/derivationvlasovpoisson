module

public import RieszChaos.Proofs.ParameterCentring
public import RieszChaos.Proofs.GoodPoints
public import RieszChaos.Information.PosteriorDefs

@[expose] public section

namespace RieszChaos.Proofs
open MeasureTheory Set
open scoped Matrix.Norms.L2Operator InnerProductSpace

theorem score_hasFDerivWithin {ell : ℕ} (s : Set (Euc ell)) (hu : UniqueDiffOn ℝ s)
    (l : Euc ell → ℝ) (hl : ContDiffOn ℝ 3 l s)
    (x : Euc ell) (hx : x∈s) (j : Fin ell) :
    let e := fun _ : Fin 1 => (EuclideanSpace.single j 1 : Euc ell)
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Euc ell) ℝ e
    HasFDerivWithinAt (fun y => scoreCoord s l y j)
      (ev ∘L (iteratedFDerivWithin ℝ 2 l s x).curryLeft) s x := by
  intro e ev
  have h := ev.hasFDerivAt.comp_hasFDerivWithinAt x ((hl.ftaylorSeriesWithin hu).fderivWithin 1 (by norm_num) x hx)
  apply h.congr
  · intro y hy
    change scoreCoord s l y j = iteratedFDerivWithin ℝ 1 l s y e
    rw [iteratedFDerivWithin_one_apply (hu y hy)]
    rfl
  · change scoreCoord s l x j = iteratedFDerivWithin ℝ 1 l s x e
    rw [iteratedFDerivWithin_one_apply (hu x hx)]
    rfl

theorem log_coordinate_lipschitz {ell : ℕ} (s : Set (Euc ell))
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (l : Euc ell → ℝ) (hl : ContDiffOn ℝ 3 l s) (A : ℝ) (hA : 0≤A)
    (hscore : ∀ x∈s, ∀ i : Fin ell, |scoreCoord s l x i|≤A)
    (x y : Euc ell) (hx : x∈s) (hy : y∈s) :
    |l y-l x|≤((ell:ℝ)*A)*‖y-x‖ := by
  have hnorm (z : Euc ell) (hz : z∈s) : ‖fderivWithin ℝ l s z‖ ≤ (ell:ℝ)*A :=
    linear_norm_entry_bound _ A hA (hscore z hz)
  exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hl.differentiableOn (by norm_num) z hz).hasFDerivWithinAt)
    hnorm hx hy

theorem score_coordinate_lipschitz {ell : ℕ} (s : Set (Euc ell))
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (l : Euc ell → ℝ) (hl : ContDiffOn ℝ 3 l s) (B : ℝ) (hB : 0≤B)
    (hhess : ∀ x∈s, ∀ i j : Fin ell, |hessCoord s l x i j|≤B)
    (x y : Euc ell) (hx : x∈s) (hy : y∈s) (j : Fin ell) :
    |scoreCoord s l y j-scoreCoord s l x j|≤((ell:ℝ)*B)*‖y-x‖ := by
  let e := fun _ : Fin 1 => (EuclideanSpace.single j 1 : Euc ell)
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Euc ell) ℝ e
  let L := fun z => ev ∘L (iteratedFDerivWithin ℝ 2 l s z).curryLeft
  have hnorm (z : Euc ell) (hz : z∈s) : ‖L z‖≤(ell:ℝ)*B := by
    apply linear_norm_entry_bound _ B hB
    intro i
    change |iteratedFDerivWithin ℝ 2 l s z (Fin.cons (EuclideanSpace.single i 1) e)|≤B
    have he : Fin.cons (EuclideanSpace.single i (1:ℝ)) e =
        fun r => EuclideanSpace.single (if r=0 then i else j) 1 := by funext r; fin_cases r <;> rfl
    rw [he]
    exact hhess z hz i j
  exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => score_hasFDerivWithin s hu l hl z hz j) hnorm hx hy


theorem density_diff_of_log_bound (u v L : ℝ) (hu : 0<u) (hv : 0<v)
    (hL : 0≤L) (hlog : |Real.log v-Real.log u|≤L) :
    |v-u|≤(Real.exp L*L)*u := by
  have he (z : ℝ) (hz : z∈uIcc (Real.log u) (Real.log v)) :
      ‖Real.exp z‖≤Real.exp (Real.log u+L) := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h := (abs_le.mp hlog).2
    rw [mem_uIcc] at hz
    rcases hz with h'|h' <;> linarith
  have h := (convex_uIcc (Real.log u) (Real.log v)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt) he
    (left_mem_uIcc : Real.log u∈uIcc (Real.log u) (Real.log v))
    (right_mem_uIcc : Real.log v∈uIcc (Real.log u) (Real.log v))
  rw [Real.exp_log hv,Real.exp_log hu,Real.exp_add,Real.exp_log hu,Real.norm_eq_abs,Real.norm_eq_abs] at h
  calc
    _ ≤ u*Real.exp L*L := h.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ = _ := by ring

/-- Fisher continuity with a dimension-uniform explicit estimate, using only
the first two logarithmic derivatives and integrability of the Fisher entries. -/
theorem fisher_entry_difference {Ω : Type*} [MeasurableSpace Ω] {ell : ℕ}
    (μ : Measure Ω) (g : Euc ell → Ω → ℝ) (s : Set (Euc ell)) (hs : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hp : ∀ x∈s, ∀ z, 0<g x z)
    (hI : ∀ x∈s, Integrable (g x) μ)
    (hMass : ∀ x∈s, (∫ z,g x z ∂μ)=1)
    (hd : ∀ z, ContDiffOn ℝ 3 (fun x => Real.log (g x z)) s)
    (hsco : ∀ x∈s, ∀ i z, |scoreCoord s (fun y => Real.log (g y z)) x i|≤A)
    (hhes : ∀ x∈s, ∀ i j z, |hessCoord s (fun y => Real.log (g y z)) x i j|≤B)
    (hFI : ∀ x∈s, ∀ i j, Integrable (fun z => scoreCoord s (fun y => Real.log (g y z)) x i *
      scoreCoord s (fun y => Real.log (g y z)) x j*g x z) μ)
    (x y : Euc ell) (hx : x∈s) (hy : y∈s) (i j : Fin ell) :
    let L := (ell:ℝ)*A*‖y-x‖
    let K := (ell:ℝ)*B*‖y-x‖
    |(∫ z, scoreCoord s (fun a => Real.log (g a z)) y i *
      scoreCoord s (fun a => Real.log (g a z)) y j*g y z ∂μ) -
      (∫ z, scoreCoord s (fun a => Real.log (g a z)) x i *
      scoreCoord s (fun a => Real.log (g a z)) x j*g x z ∂μ)| ≤
      2*A*K + A^2*Real.exp L*L := by
  intro L K
  let S := fun x i z => scoreCoord s (fun a => Real.log (g a z)) x i
  let Fy := fun z => S y i z*S y j z*g y z
  let Fx := fun z => S x i z*S x j z*g x z
  have hL : 0≤L := by dsimp [L]; positivity
  have hK : 0≤K := by dsimp [K]; positivity
  have hdiff (i : Fin ell) (z : Ω) : |S y i z-S x i z|≤K :=
    score_coordinate_lipschitz s hs hu _ (hd z) B hB (fun u hu i j => hhes u hu i j z) x y hx hy i
  have hgdiff (z : Ω) : |g y z-g x z|≤(Real.exp L*L)*g x z :=
    density_diff_of_log_bound _ _ L (hp x hx z) (hp y hy z) hL
      (log_coordinate_lipschitz s hs hu _ (hd z) A hA (fun u hu i => hsco u hu i z) x y hx hy)
  have hprod (z : Ω) : |S y i z*S y j z-S x i z*S x j z|≤2*A*K := by
    rw [show S y i z*S y j z-S x i z*S x j z =
      (S y i z-S x i z)*S y j z+S x i z*(S y j z-S x j z) by ring]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ K*A+A*K := by rw [abs_mul,abs_mul]; gcongr; exact hdiff i z; exact hsco y hy j z; exact hsco x hx i z; exact hdiff j z
      _ = _ := by ring
  have hpoint (z : Ω) : |Fy z-Fx z|≤(2*A*K)*g y z+(A^2*Real.exp L*L)*g x z := by
    rw [show Fy z-Fx z = (S y i z*S y j z-S x i z*S x j z)*g y z+
      S x i z*S x j z*(g y z-g x z) by dsimp [Fy,Fx]; ring]
    calc
      _ ≤ |(S y i z*S y j z-S x i z*S x j z)*g y z|+|S x i z*S x j z*(g y z-g x z)| := abs_add_le _ _
      _ ≤ (2*A*K)*g y z + (A*A)*(Real.exp L*L*g x z) := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_pos (hp y hy z)]
        exact add_le_add (mul_le_mul_of_nonneg_right (hprod z) (hp y hy z).le)
          (mul_le_mul (mul_le_mul (hsco x hx i z) (hsco x hx j z) (abs_nonneg _) hA) (hgdiff z)
            (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hInt : Integrable (fun z => (2*A*K)*g y z+(A^2*Real.exp L*L)*g x z) μ :=
    ((hI y hy).const_mul _).add ((hI x hx).const_mul _)
  have h0 : Integrable (fun z => Fy z-Fx z) μ := (hFI y hy i j).sub (hFI x hx i j)
  change |(∫ z,Fy z ∂μ)-(∫ z,Fx z ∂μ)| ≤ _
  rw [←integral_sub (hFI y hy i j) (hFI x hx i j)]
  calc
    _ ≤ ∫ z, |Fy z-Fx z| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := integral_mono_ae h0.abs hInt (ae_of_all _ hpoint)
    _ = _ := by rw [integral_add ((hI y hy).const_mul _) ((hI x hx).const_mul _),
      integral_const_mul,integral_const_mul,hMass y hy,hMass x hx]; ring


theorem fisher_matrix_difference {ell : ℕ} (g : ParameterSpace ell → Phase → ℝ)
    (a Cstar : ℝ) (m : ℕ) (ha : 0<a) (hCs : 0<Cstar)
    (hp : ∀ x∈doubledParameterBox a ell, IsPositiveProbabilityDensity (g x))
    (hd : paramLogDerivativeBound g a m Cstar)
    (hFI : fisherEntryIntegrable g a)
    (x y : ParameterSpace ell) (hx : x∈doubledParameterBox a ell) (hy : y∈doubledParameterBox a ell) :
    let A := Cstar*(m:ℝ)^9
    let B := Cstar*(m:ℝ)^18
    let L := (ell:ℝ)*A*‖y-x‖
    let K := (ell:ℝ)*B*‖y-x‖
    ‖fisherMatrix g a y-fisherMatrix g a x‖≤(ell:ℝ)*(2*A*K + A^2*Real.exp L*L) := by
  intro A B L K
  have hconv : Convex ℝ (doubledParameterBox a ell) := by rw [doubled_box_eq_cube]; exact cube_convex 0 _
  have hu : UniqueDiffOn ℝ (doubledParameterBox a ell) := by rw [doubled_box_eq_cube]; exact cube_uniqueDiff 0 _ (by positivity)
  apply matrix_norm_entry_bound _ _ (by positivity)
  intro i j
  change |(∫ z, fisherScore g a y z i*fisherScore g a y z j*g y z) -
    (∫ z, fisherScore g a x z i*fisherScore g a x z j*g x z)| ≤ _
  exact fisher_entry_difference volume g _ hconv hu A B (by positivity) (by positivity)
    (fun η hη => (hp η hη).positive) (fun η hη => (hp η hη).integrable)
    (fun η hη => (hp η hη).integral_eq_one) hd.1
    (fun η hη i z => score_bound_on_box g a Cstar m ha hd η hη i z)
    (fun η hη i j z => hess_bound_on_box g a Cstar m hd η hη i j z) hFI
    x y hx hy i j

end RieszChaos.Proofs
