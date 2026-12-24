module
public import RepulsiveChaos.Step.Rest.ColumnDyadic
public import RepulsiveChaos.Step.Rest.WeightedDwell
public import RepulsiveChaos.Step.Rest.RowColumn

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Packing on both arrays after fixing the tuning before N. A uniform
multiplicity bound on every ball follows from component separation. -/
theorem column_packing_both (δ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hgeom : 0 < Cgeom) (tuning : StepTuning) (htuning : tuning.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata →
      s.δ=δ → s.tuning=tuning → ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom →
      ∀ back : Bool,∀ Y ∈ ({physical s,refStep s back} : Set (ℝ → Config N)),∀ j : Fin N,∀ t ∈ Icc s.a s.b,
      (∑ i ∈ S.filter (fun i => i ≠ j),charge N/(max (stepSide s.tuning N) (pairDist (Y t) i j))^3) ≤ C*logScale N^K := by
  have hc₀ := htuning.1
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp
    (logPow_rpow_small (4*Cgeom/tuning.c₀) (1/6+δ/2) 1 Kgeom (by linarith) (by norm_num))
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/tuning.c₀))
  refine ⟨1+29160*Cgeom/tuning.c₀^3,by positivity,2,max (max N₁ N₂) 2,?_⟩
  intro N hN s hs hδs htune S hS back Y hY j t ht
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  let D := spacingD N
  let L := logScale N
  let d := stepSide s.tuning N
  let q := charge N
  have hD : 0 < D := by unfold D spacingD; positivity
  have hL : 1 ≤ L := step_logScale_one_le hN2
  have hLp : 0 < L := by linarith
  have hd : 0 < d := by unfold d stepSide; rw [htune]; exact mul_pos hc₀ hD
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hqd : q=D^3 := by unfold q D charge spacingD; rw [← Real.rpow_mul_natCast hNp.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one]
  have hdEq : d=tuning.c₀*D := by unfold d stepSide D; rw [htune]
  have hqratio : q/d^3=1/tuning.c₀^3 := by rw [hqd,hdEq,mul_pow]; field_simp [hD.ne',hc₀.ne']
  have hscatter : scatterS δ N = (N:ℝ)^(-(1/6+δ/2)) := by
    unfold scatterS charge coreRadius
    rw [← Real.rpow_neg_one,← Real.rpow_sub hNp,Real.sqrt_eq_rpow,← Real.rpow_mul hNp.le]
    congr 1; ring
  have herr (i : Fin N) (hi : i ∈ S) : ‖(physical s t i).1-(refStep s back t i).1‖ ≤ d/4 := by
    have hh := hN₁ N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
    have h0 : Cgeom*L^Kgeom*scatterS δ N ≤ tuning.c₀/4 := by
      rw [hscatter]
      change (4*Cgeom/tuning.c₀)*L^Kgeom*(N:ℝ)^(-(1/6+δ/2)) ≤ 1 at hh
      have hh' := (mul_le_mul_of_nonneg_right hh hc₀.le)
      have he : ((4*Cgeom/tuning.c₀)*L^Kgeom*(N:ℝ)^(-(1/6+δ/2)))*tuning.c₀ =
          4*Cgeom*L^Kgeom*(N:ℝ)^(-(1/6+δ/2)) := by field_simp [hc₀.ne']
      rw [he] at hh'
      linarith
    have hpos := hS.2.2.2.2.1 back i hi t ht
    rw [hδs] at hpos
    refine hpos.trans ?_
    rw [hdEq]
    have hmul := mul_le_mul_of_nonneg_right h0 hD.le
    change Cgeom*L^Kgeom*D*scatterS δ N ≤ tuning.c₀*D/4
    nlinarith
  have hγ : ContinuousOn (physical s) (Icc s.a s.b) := (particleFlow_cont_all s.δ s.σ s.initial).continuousOn
  have hcomp := component_geometry (physical s) s.a s.b (stepSide s.tuning N) (ht.1.trans ht.2) hd hγ
  have hsep (i k : Fin N) (hi : i ∈ S) (hk : k ∈ S)
      (hne : ¬sameComponent (physical s) s.a s.b (stepSide s.tuning N) i k) : d/2 ≤ ‖(Y t i).1-(Y t k).1‖ := by
    have hdist := hcomp.2.2.2.1 i k hne t ht
    change d ≤ _ at hdist
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hY
    rcases hY with rfl|rfl
    · linarith
    · have hh : ‖(physical s t i).1-(physical s t k).1‖ ≤
        ‖(physical s t i).1-(refStep s back t i).1‖+
        ‖(refStep s back t i).1-(refStep s back t k).1‖+
        ‖(physical s t k).1-(refStep s back t k).1‖ := by
        have he : (physical s t i).1-(physical s t k).1 =
            ((physical s t i).1-(refStep s back t i).1)+((refStep s back t i).1-(refStep s back t k).1)+
              ((refStep s back t k).1-(physical s t k).1) := by abel
        rw [he]
        exact (norm_add_le _ _).trans (by rw [norm_sub_rev ((refStep s back t k).1)]; exact add_le_add_left (norm_add_le _ _) _)
      linarith [herr i hi,herr k hk]
  let U := S.filter (fun i => i ≠ j)
  let ρ := fun i : Fin N => pairDist (Y t) i j
  have hcount (R : ℝ) (hR : d ≤ R) : ((U.filter (fun i => ρ i ≤ R)).card:ℝ) ≤
      (729*Cgeom*L)*(R/d)^3 := by
    let B := U.filter (fun i => ρ i ≤ R)
    have hcluster (i : Fin N) (hi : i ∈ B) :
      ((B.filter (fun k => ‖(Y t k).1-(Y t i).1‖ < 2*(d/8))).card:ℝ) ≤ Cgeom*L := by
      have hiS : i ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
      have hsub : B.filter (fun k => ‖(Y t k).1-(Y t i).1‖ < 2*(d/8)) ⊆
        componentLabels (physical s) s.a s.b (stepSide s.tuning N) i := by
        intro k hk
        have hkB := (Finset.mem_filter.mp hk).1
        have hkS : k ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hkB).1).1
        unfold componentLabels
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        by_contra! hne
        have hh := hsep i k hiS hkS hne
        rw [norm_sub_rev] at hh
        linarith [(Finset.mem_filter.mp hk).2]
      have hcard : ((B.filter (fun k => ‖(Y t k).1-(Y t i).1‖ < 2*(d/8))).card:ℝ) ≤
          (componentSize (physical s) s.a s.b (stepSide s.tuning N) i:ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Nat.le_add_right _ _)
      exact hcard.trans (hS.2.2.1 i hiS)
    have hh := ball_packing_multiplicity B (fun i => (Y t i).1) (Y t j).1 R (d/8) (Cgeom*L)
      (hd.le.trans hR) (by positivity) (by positivity)
      (fun i hi => (Finset.mem_filter.mp hi).2) hcluster
    change (B.card:ℝ) ≤ _
    refine hh.trans ?_
    have hratio : (R+d/8)/(d/8) ≤ 9*(R/d) := by
      apply (div_le_iff₀ (by positivity : 0<d/8)).mpr
      field_simp [hd.ne']
      linarith
    have hratio0 : 0 ≤ (R+d/8)/(d/8) := div_nonneg (add_nonneg (hd.le.trans hR) (by positivity)) (by positivity)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio0 hratio 3) (by positivity : 0 ≤ Cgeom*L)).trans_eq (by ring)
  obtain ⟨J,hJ,hJ'⟩ := dyadic_count_for_N N hN2
  have hdlarge : 1 ≤ (N:ℝ)^2*d := by
    have hcn : 1 ≤ (N:ℝ)*tuning.c₀ := by
      have hh := hN₂ N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
      exact ((div_le_iff₀ hc₀).mp hh)
    have hND : 1 ≤ (N:ℝ)*D := by
      unfold D spacingD
      nth_rw 1 [← Real.rpow_one (N:ℝ)]
      rw [← Real.rpow_add hNp]
      exact Real.one_le_rpow hn (by norm_num)
    rw [hdEq]
    calc
      _ ≤ ((N:ℝ)*tuning.c₀)*((N:ℝ)*D) := by nlinarith
      _ = _ := by ring
  have hJd : 1 ≤ (2:ℝ)^J*d := hdlarge.trans (mul_le_mul_of_nonneg_right hJ.le hd.le)
  have hsum := dyadic_inverse_cube_sum U ρ q d (729*Cgeom*L) hq hd (by positivity) J hJd hcount
  have hcard : (U.card:ℝ) ≤ N := by exact_mod_cast (U.card_le_univ.trans_eq (Fintype.card_fin N))
  have hqN : q*(N:ℝ)=1 := by unfold q charge; field_simp [hNp.ne']
  have hconst : q*(U.card:ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left hcard hq).trans_eq hqN
  change (∑ i ∈ U,q/(max d (ρ i))^3) ≤ (1+29160*Cgeom/tuning.c₀^3)*L^2
  refine hsum.trans ?_
  rw [show 8*(729*Cgeom*L)*(J:ℝ)*q/d^3 = 5832*Cgeom*L*(J:ℝ)*(q/d^3) by ring,hqratio]
  change (J:ℝ) ≤ 5*L at hJ'
  have hJbound := mul_le_mul_of_nonneg_right hJ' (by positivity : 0 ≤ 5832*Cgeom*L*(1/tuning.c₀^3))
  have hL2 : 1 ≤ L^2 := by nlinarith
  ring_nf at hJbound ⊢
  linarith

/-- Exact corrected CP6b on the reference array. -/
theorem column_packing (δ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hgeom : 0 < Cgeom) (tuning : StepTuning) (ht : tuning.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.tuning = tuning →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool, ∀ j : Fin N, ∀ t ∈ Icc s.a s.b,
      (∑ i ∈ S.filter (fun i => i ≠ j), charge N/(max (stepSide s.tuning N) (pairDist (refStep s back t) i j))^3) ≤ C*logScale N^K := by
  obtain ⟨C,hC,K,N₀,h⟩ := column_packing_both δ T pad Cdata cdata Cgeom Kgeom hδ hδ' hgeom tuning ht
  exact ⟨C,hC,K,N₀,fun N hN s hs hδs htune S hS back => h N hN s hs hδs htune S hS back (refStep s back) (by simp)⟩

end RepulsiveChaos.StepRest
