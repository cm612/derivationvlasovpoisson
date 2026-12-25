module

public import RieszChaos.ProofsB.Mid.MidPrimitiveSecondRow
public import RieszChaos.ProofsB.Mid.MidActualIProjection
public import RieszChaos.ProofsB.ShlM1Sup

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Unconditional unshifted proper i-projection for the actual shell
primitive and both true A/LU impulses. This is the manuscript's
C sqrt(h) r^d L B^d term after dividing LU or A by L. -/
theorem mid_shell_i_projection {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ h₀ : ℝ,0<h₀ ∧ ∃ C : ℝ,0≤C ∧ ∀ r h : ℝ,0 < r → r ≤ h → h ≤ h₀ →
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤1→
      ∀ c B ν : ℝ,0<c→c≤B→B≤L→2*B≤1→0<ν→ν≤1→
      let p := shlP T h α χ r f Φ s
      let F := n2A α f χ B c ν L s Φ
      let G := n2LU α f χ B c ν L s Φ
      let μ := vlasovMeasure f s
      let V (U : Phase→Phase→Pos) (i j k : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2 (U i k)
      let R := C*(shellJ B c+1 : ℕ)*L^2*B^d*Real.sqrt h*r^d
      (∫ q : Phase×Phase,midProjI μ (V F) q.1 q.2^2 ∂(μ.prod μ))≤R^2 ∧
      (∫ q : Phase×Phase,midProjI μ (V G) q.1 q.2^2 ∂(μ.prod μ))≤R^2 := by
  obtain ⟨C1,hC1,H1⟩ := mid_actual_i_projection hα hα2 hbase hframe hχ
  obtain ⟨h₁,hh₁,C2,hC2,H2⟩ := mid_primitive_second_row hα.1 hα2 hd hdα hdhalf hbase hframe hχ
  obtain ⟨h₂,hh₂,Cs,hCs,HS⟩ := shl_M1_sup_thm hα.1 hα2 hd hdα hdhalf hχ hbase hframe
  refine ⟨min 1 (min h₁ h₂),by positivity,C1*C2,by positivity,?_⟩
  intro r h hr hrh hh0 s hs L hL hL1 c B ν hc hcB hBL hB2 hν hν1
  have hh : 0<h := hr.trans_le hrh
  have hh1 : h≤1 := hh0.trans (min_le_left _ _)
  have hh2 : h≤h₁ := hh0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh3 : h≤h₂ := hh0.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨K,hK,HK⟩ := mid_primitive_reg_bound hα hbase hframe hχ hr
  obtain ⟨hp,hpm,hDpm,hDpb⟩ := HK s hs h hh hh1
  have hpb := HS r h s hr hrh hh3 hs
  have hprow : ∀ i,∫ j,shlP T h α χ r f Φ s i j^2 ∂(vlasovMeasure f s)≤(C2*Real.sqrt h*r^d)^2 :=
    fun i=>(H2 r h hr hrh hh2 s hs i).2
  dsimp only
  generalize he : shlP T h α χ r f Φ s = p at *
  let P₀ := Cs*r^(-1+d)+K*h
  let P := C2*Real.sqrt h*r^d
  have hP₀ : 0≤P₀ := by unfold P₀; positivity
  have hP : 0≤P := by unfold P; positivity
  have hpb' (i j : Phase) : |p i j|≤P₀ := (hpb i j).trans (le_add_of_nonneg_right (by positivity))
  have hDpb' (i j : Phase) : ‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖≤P₀ :=
    (hDpb i j).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨A,U⟩ := H1 s hs L hL hL1 c B ν d hc hcB hBL hB2 hν hν1 hd hdhalf hdα p hp hpm hDpm P₀ P hP₀ hP hpb' hDpb' hprow
  have heR : C1*(shellJ B c+1 : ℕ)*L^2*B^d*P=C1*C2*(shellJ B c+1 : ℕ)*L^2*B^d*Real.sqrt h*r^d := by unfold P; ring
  rw [heR] at A U
  exact ⟨A,U⟩

end RieszChaos.ProofsB
