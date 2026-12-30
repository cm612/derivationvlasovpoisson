module
public import RieszChaos.ProofsB.InfoData.AffinityWeight
public import RieszChaos.ProofsB.InfoData.AffinityRate

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Finset
open scoped InnerProductSpace Topology

/-- Product of factors with relative derivatives. -/
theorem w1_product_relative_deriv {ι : Type*} (I : Finset ι)
    (f : ι→ℝ→ℝ) (r : ι→ℝ) (t : ℝ)
    (h : ∀ i∈I,HasDerivAt (f i) (f i t*r i) t) :
    HasDerivAt (fun u=>∏ i∈I,f i u) ((∏ i∈I,f i t)*(∑ i∈I,r i)) t := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const t (1:ℝ))
  | @insert i I hi ih =>
    have hi' := h i (mem_insert_self _ _)
    have hI := ih (fun j hj=>h j (mem_insert_of_mem hj))
    simp only [prod_insert hi,sum_insert hi]
    have H := hi'.mul hI
    exact H.congr_deriv (by ring)

/-- Exact derivative of a reference factor along an actual path, including
the weighted reference mixture. The streaming part of the Vlasov density
cancels and the polynomial weight absorbs the streaming of W. -/
theorem w1_fixedQ_path_rate {T : ℝ} {x : FixedDatumRaw} (hx : IsFiniteFixedDatum 1 T x)
    (choice : FixedQChoice) (N : ℕ) (Z : ℝ→Phase) (t : ℝ)
    (ht : t∈Ioo 0 T) (A : Pos) (hZ : HasDerivAt Z (velocity (Z t),A) t) :
    ∃ D : ℝ,HasDerivAt (fun s=>fixedQ choice (fixedDatumProfile x) N s (Z s)) D t ∧
    |D| ≤ fixedQ choice (fixedDatumProfile x) N t (Z t) *
      ((‖velocityScore (fixedDatumProfile x) t (Z t)‖+8)*
        (1+‖rieszField 2 (fixedDatumProfile x) t (position (Z t))‖+‖A‖)) := by
  let f := fixedDatumProfile x
  let z := Z t
  let E := rieszField 2 f t (position z)
  let d := f t z*inner ℝ (velocityScore f t z) (A-E)
  have ht' : t∈fixedTimeInterval T := ⟨ht.1.le,ht.2.le⟩
  have hF : HasFDerivWithinAt (fun p : ℝ×Phase=>f p.1 p.2)
      (fderivWithin ℝ (fun p : ℝ×Phase=>f p.1 p.2) (fixedTimeInterval T×ˢ univ) (t,z))
      (fixedTimeInterval T×ˢ univ) (t,z) :=
    ((hx.classical.contDiffOn.differentiableOn one_ne_zero) (t,z) ⟨ht',mem_univ z⟩).hasFDerivWithinAt
  have hS : (fixedTimeInterval T ×ˢ (univ : Set Phase)) ∈ 𝓝 (t,z) := by
    apply prod_mem_nhds
    exacts [Icc_mem_nhds ht.1 ht.2,Filter.univ_mem]
  have hf := (hF.hasFDerivAt hS).comp_hasDerivAt t ((hasDerivAt_id t).prodMk hZ)
  have hf' : HasDerivAt (fun s=>f s (Z s)) d t := by
    apply hf.congr_deriv
    exact w1_fixed_vlasov_rate hx ht' z A
  have hW := w1_fixedW_hasDerivAt Z t A hZ
  let R := (‖velocityScore f t z‖+8)*(1+‖E‖+‖A‖)
  have hR : 0≤R := by dsimp [R]; positivity
  have hfpos : 0≤f t z := (hx.positive t ht' z).le
  have hfd : |d|≤f t z*R := by
    dsimp [d]
    rw [abs_mul,abs_of_nonneg hfpos]
    apply mul_le_mul_of_nonneg_left _ hfpos
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
    dsimp [R]
    nlinarith [norm_nonneg (velocityScore f t z),norm_nonneg A,norm_nonneg E]
  have hWd : |fixedW z*w1_fixedW_rate z A|≤fixedW z*R := by
    rw [abs_mul,abs_of_pos (fixedW_pos z)]
    apply mul_le_mul_of_nonneg_left _ (fixedW_pos z).le
    refine (w1_fixedW_rate_bound z A).trans ?_
    dsimp [R]
    nlinarith [norm_nonneg (velocityScore f t z),norm_nonneg A,norm_nonneg E]
  cases choice with
  | pure => exact ⟨d,hf',hfd⟩
  | mixture =>
    let a := 1-(N:ℝ)⁻¹
    let b := (N:ℝ)⁻¹
    have ha : 0≤a := one_sub_inv_nat_nonneg N
    have hb : 0≤b := inv_nonneg.mpr (Nat.cast_nonneg N)
    refine ⟨a*d+b*(fixedW z*w1_fixedW_rate z A), (hf'.const_mul a).add (hW.const_mul b),?_⟩
    change |a*d+b*(fixedW z*w1_fixedW_rate z A)|≤(a*f t z+b*fixedW z)*R
    calc
      _ ≤ |a*d|+|b*(fixedW z*w1_fixedW_rate z A)| := abs_add_le _ _
      _ ≤ a*(f t z*R)+b*(fixedW z*R) := by
        rw [show |a*d|=a*|d| by rw [abs_mul,abs_of_nonneg ha],
          show |b*(fixedW z*w1_fixedW_rate z A)|=b*|fixedW z*w1_fixedW_rate z A| by rw [abs_mul,abs_of_nonneg hb]]
        exact add_le_add (mul_le_mul_of_nonneg_left hfd ha) (mul_le_mul_of_nonneg_left hWd hb)
      _ = _ := by ring

end RieszChaos.ProofsB
