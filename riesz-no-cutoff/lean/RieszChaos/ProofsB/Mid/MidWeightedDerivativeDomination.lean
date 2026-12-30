module

public import RieszChaos.ProofsB.Mid.MidPhysicalDerivativeDomination

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Finset
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

/-- A positive shell sum for the physical derivative, discarding
the velocity restriction only in the force-weighted row. The
spatial term has the exact u and a_j^(-1−α), the velocity term the
exact ν⁻¹ and a_j^(-α). -/
theorem mid_weighted_derivative_domination {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ u : ℝ,0≤u→u≤1→s+u≤T+1→
      ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ p z : Phase,
      let S1 := ∑ j∈Finset.range (shellJ B (c/2)),
        ({w : Phase | ‖relPos Φ (s+u) s w p‖≤ shellA B j}).indicator
          (fun _=>u*(shellA B j)^(-1-α)) z
      let S2 := ∑ j∈Finset.range (shellJ B (c/2)),
        ({w : Phase | ‖relPos Φ (s+u) s w p‖≤ shellA B j}).indicator
          (fun _=>(shellA B j)^(-α)) z
      midRawDerivNorm α χ B c ν Φ (s+u) s z p≤C*(S1+ν⁻¹*S2) ∧
      midRawDerivNorm α χ B c ν Φ (s+u) s p z≤C*(S1+ν⁻¹*S2) := by
  obtain ⟨D,hD,H⟩ := mid_physical_derivative_domination hα hbase hframe hχ
  let C := D*max ((2:ℝ)^(1+α)) ((2:ℝ)^α)
  have hC : 0≤C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro s hs u hu hu1 ht c B ν hc hcB hν p z S1 S2
  have hB : 0<B := hc.trans_le hcB
  let Y := ‖relPos Φ (s+u) s z p‖
  let W := ‖relVel Φ (s+u) s z p‖
  let J := Finset.range (shellJ B (c/2))
  let A (j : ℕ) := shellA B j
  have hA (j : ℕ) : 0<A j := shellA_pos hB j
  have hpow (q : ℝ) (j : ℕ) : (A j/2)^(-q)=(2:ℝ)^q*(A j)^(-q) := by
    rw [Real.div_rpow (hA j).le (by norm_num : 0≤(2:ℝ)),Real.rpow_neg (by norm_num : 0≤(2:ℝ)),div_inv_eq_mul,mul_comm]
  have h1 := mid_closed_annulus_power_le_shell hc hcB (p:=1+α) (by linarith) (r:=Y)
  have h2 := mid_closed_annulus_power_le_shell hc hcB (p:=α) (by linarith) (r:=Y)
  have h1' : D*u*midPhysicalSpatialWeight α Φ (s+u) s c B p z≤
      D*(2:ℝ)^(1+α)*S1 := by
    change D*u*(if c≤Y ∧ Y≤2*B then Y^(-(1+α)) else 0)≤_
    refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0≤D*u)).trans_eq ?_
    unfold S1
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _=>?_ )
    change D*u*((A j/2)^(-(1+α))*(if Y≤A j then 1 else 0))=
      D*(2:ℝ)^(1+α)*({w : Phase | ‖relPos Φ (s+u) s w p‖≤A j}).indicator (fun _=>u*(A j)^(-1-α)) z
    rw [hpow]
    have he : -(1+α)= -1-α := by ring
    rw [he]
    by_cases hj : Y≤A j
    · rw [if_pos hj,indicator_of_mem (show z∈{w : Phase | ‖relPos Φ (s+u) s w p‖≤A j} from hj)]
      ring
    · rw [if_neg hj,indicator_of_notMem (show z∉{w : Phase | ‖relPos Φ (s+u) s w p‖≤A j} from hj)]
      ring
  have h2' : D/ν*midPhysicalVelocityWeight α Φ (s+u) s c B ν p z≤
      D*(2:ℝ)^α*ν⁻¹*S2 := by
    have h : midPhysicalVelocityWeight α Φ (s+u) s c B ν p z≤(if c≤Y ∧ Y≤2*B then Y^(-α) else 0) := by
      change (if c≤Y ∧ Y≤2*B ∧ ν≤W ∧ W≤2*ν then Y^(-α) else 0)≤_
      by_cases hy : c≤Y ∧ Y≤2*B
      · rw [if_pos hy]; split_ifs <;> first | exact le_rfl | positivity
      · have hn : ¬(c≤Y ∧ Y≤2*B ∧ ν≤W ∧ W≤2*ν) := fun H=>hy ⟨H.1,H.2.1⟩
        rw [if_neg hy,if_neg hn]
    refine (mul_le_mul_of_nonneg_left (h.trans h2) (by positivity : 0≤D/ν)).trans_eq ?_
    unfold S2
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _=>?_ )
    change D/ν*((A j/2)^(-α)*(if Y≤A j then 1 else 0))=
      D*(2:ℝ)^α*ν⁻¹*({w : Phase | ‖relPos Φ (s+u) s w p‖≤A j}).indicator (fun _=>(A j)^(-α)) z
    rw [hpow]
    by_cases hj : Y≤A j
    · rw [if_pos hj,indicator_of_mem (show z∈{w : Phase | ‖relPos Φ (s+u) s w p‖≤A j} from hj)]
      ring
    · rw [if_neg hj,indicator_of_notMem (show z∉{w : Phase | ‖relPos Φ (s+u) s w p‖≤A j} from hj)]
      ring
  have hS10 : 0≤S1 := Finset.sum_nonneg (fun j _=>indicator_nonneg (fun _ _=>by positivity [hA j]) _)
  have hS20 : 0≤S2 := Finset.sum_nonneg (fun j _=>indicator_nonneg (fun _ _=>by positivity [hA j]) _)
  have hC1 : D*(2:ℝ)^(1+α)≤C := mul_le_mul_of_nonneg_left (le_max_left _ _) hD
  have hC2 : D*(2:ℝ)^α≤C := mul_le_mul_of_nonneg_left (le_max_right _ _) hD
  have HH : D*u*midPhysicalSpatialWeight α Φ (s+u) s c B p z+D/ν*midPhysicalVelocityWeight α Φ (s+u) s c B ν p z≤C*(S1+ν⁻¹*S2) := (add_le_add h1' h2').trans
    ((add_le_add (mul_le_mul_of_nonneg_right hC1 hS10)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (inv_nonneg.mpr hν.le)) hS20)).trans_eq (by ring))
  exact ⟨(H s hs u hu hu1 ht c B ν hc hcB hν p z).1.trans HH,(H s hs u hu hu1 ht c B ν hc hcB hν p z).2.trans HH⟩

end RieszChaos.ProofsB
