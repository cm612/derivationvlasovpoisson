module

public import RieszChaos.ProofsB.Mid.MidN4ShellActual
public import RieszChaos.ProofsB.Mid.MidTripleNormScale

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Actual N4 normalized triple-sum estimate for g evaluated at A/N and applied
to A/L or U=LU/L. All physical shift, kernel, measure, centering, and N2
row inputs are discharged. The three quantitative M3 rows G, M₂, M₁
remain explicit, as mandated by team ownership. -/
theorem mid_N4_shell_normalized {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hbase : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ h₀ L₀ C K CF CI CS CD : ℝ,0<h₀ ∧ 0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤K ∧ 0≤CF ∧ 0≤CI ∧ 0≤CS ∧ 0≤CD ∧
      ∀ r h : ℝ,0 < r → r ≤ h → h ≤ h₀ → ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→
      ∀ c B ν : ℝ,0<c→c≤B→B≤L→4*B≤1→0<ν→ν≤1→∀ N : ℕ,0<N→
      (1+C+K*C)*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4→C*L/(N:ℝ)≤1/4→
      ∀ tri : Bool,
      let p := shlP T h α χ r f Φ s
      let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
      let A := n2A α f χ B c ν L s Φ
      let U := if tri then A else n2LU α f χ B c ν L s Φ
      let μ := vlasovMeasure f s
      (∀ x : Pos,∀ j : Phase,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))→
      Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
      ∀ K' G M₂ M₁ : ℝ,0≤K'→0≤G→0≤M₂→0≤M₁→
      (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤K')→
      (∀ i : Phase,∫ j,‖g i j‖^2 ∂μ≤G^2)→
      (∀ i : Phase,∫ j,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖^2 ∂μ≤M₂^2)→
      (∀ j : Phase,∫⁻ i,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖ ∂μ≤ENNReal.ofReal M₁)→
      let V (i j k : Phase) := g (i.1,i.2+(N:ℝ)⁻¹•A i k) j (L⁻¹ • U i k)
      let J : ℝ := shellJ B c
      let R := CF*G*Real.sqrt L*J*B^d/(Real.sqrt N*L)+CI*(J+1)*L*B^d*Real.sqrt h*r^d+
        CS*J^2*B^(2*d)*M₂/N+CD*J^2*B^(2*d)*M₁/Real.sqrt N
      (∫ Z : Fin N→Phase,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k)))^2
        ∂(Measure.pi fun _ : Fin N=>μ))≤720*R^2 := by
  obtain ⟨h₀,L₀,C,K,CF,CI,CS,CD,hh₀,hL₀,hL₀1,hC,hK,hCF,hCI,hCS,hCD,H⟩ := mid_N4_shell_actual hα hα2 hd hdhalf hdα hbase hframe hχ
  refine ⟨h₀,L₀,C,K,CF,CI,CS,CD,hh₀,hL₀,hL₀1,hC,hK,hCF,hCI,hCS,hCD,?_⟩
  intro r h hr hrh hhh s hs L hL hLL c B ν hc hcB hBL hB4 hν hν1 N hN hsmall hsmallL tri p g A U μ hgd hDgm K' G M₂ M₁ hK' hG hM₂ hM₁ hDb hg hD2 hD1 V J R
  have HH := H r h hr hrh hhh s hs L hL hLL c B ν hc hcB hBL hB4 hν hν1 N hN hsmall hsmallL tri hgd hDgm K' G M₂ M₁ hK' hG hM₂ hM₁ hDb hg hD2 hD1
  let W (i j k : Phase) := g (i.1,i.2+(N:ℝ)⁻¹•A i k) j (U i k)
  let S := CF*G*Real.sqrt L*J*B^d/Real.sqrt N+CI*(J+1)*L^2*B^d*Real.sqrt h*r^d+
        CS*L*J^2*B^(2*d)*M₂/N+Real.sqrt N*(CD*L*J^2*B^(2*d)*M₁/N)
  have H' := mid_triple_moment_div (μ:=μ) W hL (by norm_num : (0:ℝ)≤720) (R:=S) HH
  have he (i j k : Phase) : V i j k=L⁻¹*W i j k := by
    unfold V W
    rw [map_smul,smul_eq_mul]
  simp_rw [he]
  refine H'.trans_eq ?_
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hsn : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos_of_pos hn
  have heR : S/L=R := by
    unfold S R
    field_simp
    rw [Real.sq_sqrt hn.le]
    ring
  rw [heR]

end RieszChaos.ProofsB
