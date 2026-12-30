module

public import RieszChaos.ProofsB.Mid.MidShiftedDifferenceSingle
public import RieszChaos.ProofsB.Mid.MidImpulseProductRows
public import RieszChaos.ProofsB.Mid.MidPrimitiveRegBound
public import RieszChaos.ProofsB.Mid.MidImpulseUniform

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Both actual shifted N4 single projections for true λ n2A/N and
any bounded time-clock impulse U. The only inputs not already proved
are the M3 regularity and second derivative row of the true primitive
gradient. Fixed-cutoff Hessian bound is only for legitimacy. -/
theorem mid_shell_shifted_single_param {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ r h : ℝ,0 < r → 0 < h → h≤1 →
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤u₀→∀ c B ν : ℝ,0<c→c≤B→4*B≤1→0<ν→
      ∀ w : ℝ→ℝ,Measurable w→(∀ u∈Icc 0 L,|w u|≤1)→∀ N : ℕ,0<N→∀ lam : ℝ,0≤lam→lam≤1→
      let p := shlP T h α χ r f Φ s
      let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
      let A := n2A α f χ B c ν L s Φ
      let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
      let μ := vlasovMeasure f s
      (∀ x : Pos,∀ j : Phase,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))→
      Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
      ∀ K M : ℝ,0≤K→0≤M→
      (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤K)→
      (∀ i : Phase,∫ j,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖^2 ∂μ≤M^2)→
      let V (i j k : Phase) := (g (i.1,i.2+(lam/(N:ℝ))•A i k) j-g i j) (U i k)
      let R := C*L*(shellJ B c:ℝ)^2*B^(2*d)*M/N
      (∫ q : Phase×Phase,midProjI μ V q.1 q.2^2 ∂(μ.prod μ))≤R^2 ∧
      (∫ q : Phase×Phase,midProjK μ V q.1 q.2^2 ∂(μ.prod μ))≤R^2 := by
  obtain ⟨C,hC,u₀,hu₀,hu₀1,H⟩ := mid_impulse_product_rows hα hα2 hbase hframe
  obtain ⟨Csup,hCs,HS⟩ := mid_impulse_uniform hα.1 hbase hframe hχ
  refine ⟨C,hC,u₀,hu₀,hu₀1,?_⟩
  intro r h hr hh hh1 s hs L hL hL0 c B ν hc hcB hB4 hν w hw hwb N hN lam hlam hlam1
  have hL1 : L≤1 := hL0.trans hu₀1
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  obtain ⟨_,_,HP⟩ := mid_primitive_reg_bound hα hbase hframe hχ hr
  obtain ⟨_,_,hgm,_⟩ := HP s hs h hh hh1
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]
    exact ⟨by have H := (div_le_one hL).mpr hu.2; linarith,by have H := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  obtain ⟨hAm,_⟩ := mid_impulse_joint_measurable hα.1 hbase hframe hχ hs hL hL1 hc hcB hν (fun u=>1-u/L) hmtri htri
  obtain ⟨hUm,_⟩ := mid_impulse_joint_measurable hα.1 hbase hframe hχ hs hL hL1 hc hcB hν w hw hwb
  dsimp only
  generalize he : shlP T h α χ r f Φ s = p at *
  intro hgd hDgm K M hK hM hDb hDr
  let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
  let A := n2A α f χ B c ν L s Φ
  let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
  let Q := 2*L*c^(-α)
  let R := C*L*(shellJ B c:ℝ)^2*B^(2*d)
  have hQ : 0≤Q := by unfold Q; positivity
  have hR : 0≤R := by unfold R; positivity [hc.trans_le hcB]
  have hAb (i k : Phase) : ‖A i k‖≤Q := (HS s hs L hL hL1 c B ν hc hcB hν (fun u=>1-u/L) hmtri htri i k).1
  have hUb (i k : Phase) : ‖U i k‖≤Q := (HS s hs L hL hL1 c B ν hc hcB hν w hw hwb i k).1
  have hrowI (k : Phase) : (∫ i,‖A i k‖*‖U i k‖ ∂μ)≤R :=
    (H s hs L hL hL0 c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ (fun u=>1-u/L) w hmtri hw htri hwb k).2.2.2
  have hrowK (i : Phase) : (∫ k,‖A i k‖*‖U i k‖ ∂μ)≤R :=
    (H s hs L hL hL0 c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ (fun u=>1-u/L) w hmtri hw htri hwb i).2.2.1
  let A' (i k : Phase) := lam • A i k
  have hA'm : Measurable (Function.uncurry A') := (measurable_const (a:=lam)).smul hAm
  have hA'b (i k : Phase) : ‖A' i k‖≤Q := by
    unfold A'
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hlam]
    exact (mul_le_of_le_one_left (norm_nonneg _) hlam1).trans (hAb i k)
  have hrowI' (k : Phase) : (∫ i,‖A' i k‖*‖U i k‖ ∂μ)≤R := by
    have he (i : Phase) : ‖A' i k‖*‖U i k‖=lam*(‖A i k‖*‖U i k‖) := by
      unfold A'
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hlam]
      ring
    simp_rw [he,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hrowI k) hlam).trans (mul_le_of_le_one_left hR hlam1)
  have hrowK' (i : Phase) : (∫ k,‖A' i k‖*‖U i k‖ ∂μ)≤R := by
    have he (k : Phase) : ‖A' i k‖*‖U i k‖=lam*(‖A i k‖*‖U i k‖) := by
      unfold A'
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hlam]
      ring
    simp_rw [he,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hrowK i) hlam).trans (mul_le_of_le_one_left hR hlam1)
  have H := mid_shifted_difference_single_of_rows (μ:=μ) g A' U hgd hgm hA'm hUm hDgm hN hK hM hQ hR hDb hDr hA'b hUb hrowI' hrowK'
  have he (i k : Phase) : (N:ℝ)⁻¹•A' i k=(lam/(N:ℝ))•A i k := by
    unfold A'
    rw [smul_smul,div_eq_mul_inv,mul_comm]
  simp_rw [he] at H
  exact H

end RieszChaos.ProofsB
