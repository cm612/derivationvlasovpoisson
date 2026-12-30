module
public import RieszChaos.ProofsB.Mid.MidPhysicalComplement
public import RieszChaos.ProofsB.Mid.MidOuterKernelJoint
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Finset Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
/-- The normalized distinct tuple statistic is measurable whenever the
four-variable kernel is. -/
theorem mid_quad_stat_measurable {N : ℕ} (V : Phase→Phase→Phase→Phase→ℝ)
    (hV : Measurable (fun q : Phase×Phase×Phase×Phase=>V q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    Measurable (fun X : Config N=>((N:ℝ)^2)⁻¹*(∑ q : Fin 4→Fin N,beTuple (fun z=>V (z 0) (z 1) (z 2) (z 3)) q X)) := by
  have hm : Measurable (fun z : Fin 4→Phase=>(z 0,z 1,z 2,z 3)) :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3)))
  have hK : Measurable (fun z : Fin 4→Phase=>V (z 0) (z 1) (z 2) (z 3)) :=
    hV.comp hm
  exact measurable_const.mul (Finset.measurable_sum _ (fun q _=>be_measurable_tuple hK q))
/-- Any finite bounded tuple statistic is square-integrable. This
is solely a fixed-scale legitimacy fact. -/
theorem mid_quad_stat_integrable {N : ℕ} {μ : Measure (Config N)} [IsFiniteMeasure μ]
    (V : Phase→Phase→Phase→Phase→ℝ)
    (hV : Measurable (fun q : Phase×Phase×Phase×Phase=>V q.1 q.2.1 q.2.2.1 q.2.2.2))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i j k m,|V i j k m| ≤ B) :
    Integrable (fun X : Config N=>(((N:ℝ)^2)⁻¹*(∑ q : Fin 4→Fin N,beTuple (fun z=>V (z 0) (z 1) (z 2) (z 3)) q X))^2) μ := by
  let W := fun X : Config N=>((N:ℝ)^2)⁻¹*(∑ q : Fin 4→Fin N,beTuple (fun z=>V (z 0) (z 1) (z 2) (z 3)) q X)
  have hW := mid_quad_stat_measurable (N:=N) V hV
  have hq (q : Fin 4→Fin N) (X : Config N) : |beTuple (fun z=>V (z 0) (z 1) (z 2) (z 3)) q X| ≤ B := by
    unfold beTuple
    split_ifs
    · exact hb _ _ _ _
    · simpa using hB
  have hWb (X : Config N) : |W X| ≤ ((N:ℝ)^2)⁻¹*((Fintype.card (Fin 4→Fin N):ℝ)*B) := by
    unfold W
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((N:ℝ)^2)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _q : Fin 4→Fin N,B := Finset.sum_le_sum (fun q _=>hq q X)
      _ = _ := by simp
  exact (integrable_const ((((N:ℝ)^2)⁻¹*((Fintype.card (Fin 4→Fin N):ℝ)*B))^2)).mono'
    (hW.pow_const 2).aestronglyMeasurable (ae_of_all _ fun X=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hWb X) 2)
/-- Exact tuple representation and measurability of the grouped
inner statistic, including the singular force. -/
theorem mid_grouped_quad_measurable {N : ℕ} (V : Phase→Phase→Phase→Phase→ℝ)
    (hV : Measurable (fun q : Phase×Phase×Phase×Phase=>V q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    Measurable (fun X : Config N=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j m=>∑ k∈univ \ {i,j,m},V (X i) (X j) (X k) (X m))) := by
  have he (X : Config N) : midTripleSum (fun i j m=>∑ k∈univ \ {i,j,m},V (X i) (X j) (X k) (X m))=
      ∑ q : Fin 4→Fin N,beTuple (fun z=>V (z 0) (z 1) (z 2) (z 3)) q X := by
    rw [←mid_force_reindex (fun i j k m=>V (X i) (X j) (X k) (X m)),mid_complement_tuple_sum]
    rfl
  simp_rw [he]
  exact mid_quad_stat_measurable V hV
end RieszChaos.ProofsB
