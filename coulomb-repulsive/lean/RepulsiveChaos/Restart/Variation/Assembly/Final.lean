module
public import RepulsiveChaos.Restart.Variation.Assembly.Exponents
public import RepulsiveChaos.Restart.Variation.Assembly.FinalEvents

@[expose] public section
namespace RepulsiveChaos.VariationAssembly
open MeasureTheory Set Classical
open scoped ENNReal

/-- The two exact deterministic colour-conclusion interfaces of section G.
They are supplied by the separate writer, not assumptions of the frozen theorem. -/
def VTSignedInput : Prop :=
  ∀ (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball B C₁ Cb : ℝ) (Kb : ℕ) (γ₀ γf η₅ η₆ Bud Bg Bm Cgg BI : ℝ) (GJ : Finset (Fin N) → Set (Config N))
    (Z : Config N) (S₀ : Finset (Fin N))
    (hF : VTShellFacts δ N late sh f φ b ball Bg Bm Cgg BI)
    (hP : VTProfile δ σ f φ a b back late sh ball B C₁ Cb Kb γ₀ η₅ η₆ Bud GJ Z S₀)
    (hnum : NumProfile δ N (shellU δ N sh.r) (shellEll δ N late sh.r) (shellMass δ N late sh.r) (lagEnd δ N late)
      Bg Bm Cgg BI B C₁ Cb Kb γ₀ γf η₅ η₆)
    (hN : 2 ≤ N) (hell : 0 < shellEll δ N late sh.r) (hU : 0 ≤ shellU δ N sh.r) (hBg : 0 ≤ Bg) (hBm : 0 ≤ Bm) (hC₁ : 0 ≤ C₁) (hCb : 0 ≤ Cb)
    (hB : 0 ≤ B) (hLb : 0 ≤ Cb*logScale N^Kb) (S : Finset (Fin N)) (hS : S ⊆ S₀) (hlist : ((N-S.card:ℕ):ℝ) ≤ Bud),
    |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), shellGradient δ N late sh f φ b (Z i) (Z j)
        (coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z Finset.univ i).1| ≤
      likelihoodScale δ N*spacingD N*(N:ℝ)^(-γf)

def VTPositiveInput : Prop :=
  ∀ (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball B C₁ Cb : ℝ) (Kb : ℕ) (γ₀ γf η₅ η₆ Bud Bg Bm Cgg BI : ℝ) (GJ : Finset (Fin N) → Set (Config N))
    (Z : Config N) (S₀ : Finset (Fin N))
    (hF : VTShellFacts δ N late sh f φ b ball Bg Bm Cgg BI)
    (hP : VTProfile δ σ f φ a b back late sh ball B C₁ Cb Kb γ₀ η₅ η₆ Bud GJ Z S₀)
    (hnum : NumProfile δ N (shellU δ N sh.r) (shellEll δ N late sh.r) (shellMass δ N late sh.r) (lagEnd δ N late)
      Bg Bm Cgg BI B C₁ Cb Kb γ₀ γf η₅ η₆)
    (hN : 2 ≤ N) (hell : 0 < shellEll δ N late sh.r) (hU : 0 ≤ shellU δ N sh.r) (hBg : 0 ≤ Bg) (hBm : 0 ≤ Bm) (hCb : 0 ≤ Cb)
    (hB : 0 ≤ B) (hC₁ : 0 < C₁) (hLb : 0 ≤ Cb*logScale N^Kb) (S : Finset (Fin N)) (hS : S ⊆ S₀)
    (hlist : ((N-S.card:ℕ):ℝ) ≤ Bud),
    (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), costClamp δ N late sh ball φ b (Z i) (Z j)
        (C₁*‖coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z Finset.univ i‖/
          shellEll δ N late sh.r)) ≤
      likelihoodScale δ N*spacingD N*(N:ℝ)^(-γf)

def VTLastInput : Prop :=
  ∀ {N' : ℕ} (S₀ : Finset (Fin N')) (Z : Config N') (I : Phase → Phase → ℝ) (U ell m Λ X : ℝ)
    (hell : 0 < ell) (hU : 0 ≤ U) (hΛ : 0 ≤ Λ)
    (hrows : ∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), I (Z i) (Z j)) ≤ Λ*(1+m))
    (hI : ∀ z z', 0 ≤ I z z') (hm : 0 ≤ m) (hratio : U*(1+m)/ell ≤ X),
    ∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), U*I (Z i) (Z j)/ell) ≤ Λ*X

set_option maxHeartbeats 1000000 in
theorem vt11_at_array (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball ball' B C₁ Cb Cdel : ℝ) (Kb Kdel : ℕ) (γ₀ γf η₅ η₆ Bg Bm Cgg BI : ℝ)
    (GJ : Finset (Fin N) → Set (Config N)) (Z : Config N) (S₀ : Finset (Fin N))
    (hF : VTShellFacts δ N late sh f φ b ball' Bg Bm Cgg BI)
    (hP : VTProfile δ σ f φ a b back late sh ball' B C₁ Cb Kb γ₀ η₅ η₆
      (Cb*logScale N^Kb*likelihoodScale δ N+Cdel*logScale N^Kdel*likelihoodScale δ N) GJ Z S₀)
    (hnum : NumProfile δ N (shellU δ N sh.r) (shellEll δ N late sh.r) (shellMass δ N late sh.r) (lagEnd δ N late)
      Bg Bm Cgg BI B C₁ Cb Kb γ₀ γf η₅ η₆)
    (hN : 2 ≤ N) (hell : 0 < shellEll δ N late sh.r) (hU : 0 ≤ shellU δ N sh.r) (hBg : 0 ≤ Bg) (hBm : 0 ≤ Bm)
    (hCb : 0 ≤ Cb) (hB : 0 ≤ B) (hC₁ : 0 < C₁) (hLb : 0 ≤ Cb*logScale N^Kb)
    (hmonoI : ∀ z z', shellVisit δ N late sh.r ball φ b z z' ≤ shellVisit δ N late sh.r ball' φ b z z')
    (hmonoM : ∀ z z' (w : ℝ), 0 ≤ w → shellTaylorCost δ N late sh ball φ b z z' w ≤ costClamp δ N late sh ball' φ b z z' w)
    (hratio : shellU δ N sh.r*(1+shellMass δ N late sh.r)/shellEll δ N late sh.r ≤
      coreM δ N*avgTau δ N+(avgTau δ N)^2)
    (hSigned : VTSignedInput) (hPositive : VTPositiveInput) (hLast : VTLastInput) :
    ((N-S₀.card:ℕ):ℝ) ≤ Cb*logScale N^Kb*likelihoodScale δ N ∧
    (∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), shellVisit δ N late sh.r ball φ b (Z i) (Z j)) ≤
        Cb*logScale N^Kb*(1+shellMass δ N late sh.r)) ∧
    ∀ S ⊆ S₀, ((S₀.card-S.card:ℕ):ℝ) ≤ Cdel*logScale N^Kdel*likelihoodScale δ N →
      ((back = false) →
        |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), shellGradient δ N late sh f φ b (Z i) (Z j)
          (coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z Finset.univ i).1| ≤
          likelihoodScale δ N*spacingD N*(N:ℝ)^(-γf)) ∧
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), shellTaylorCost δ N late sh ball φ b (Z i) (Z j)
          (C₁*‖coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z Finset.univ i‖/
            shellEll δ N late sh.r)) ≤ likelihoodScale δ N*spacingD N*(N:ℝ)^(-γf) ∧
      (∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i),
        shellU δ N sh.r*shellVisit δ N late sh.r ball φ b (Z i) (Z j)/shellEll δ N late sh.r) ≤
        Cb*logScale N^Kb*(coreM δ N*avgTau δ N+(avgTau δ N)^2)) := by
  let U := shellU δ N sh.r
  let ell := shellEll δ N late sh.r
  let m := shellMass δ N late sh.r
  let D := spacingD N
  let Λ := Cb*logScale N^Kb
  let I := shellVisit δ N late sh.r ball φ b
  let I' := shellVisit δ N late sh.r ball' φ b
  have hD : 0≤D := by unfold D spacingD;positivity
  have hm : 0≤m := by unfold m shellMass lagEnd;split <;> first | (unfold avgTau;positivity) | (unfold radiusR;positivity)
  have hrows (i : Fin N) (hi : i∈S₀) : (∑ j∈S₀.filter (fun j=>j≠i),I (Z i) (Z j))≤Λ*(1+m) :=
    (Finset.sum_le_sum fun j _=>hmonoI _ _).trans (hP.base.rows i hi)
  refine ⟨hP.base.card,hrows,?_⟩
  intro S hS hdel
  have hlist := list_budget S₀ S hS _ _ hP.base.card hdel
  refine ⟨fun _=>hSigned δ σ f φ a b back late sh ball' B C₁ Cb Kb γ₀ γf η₅ η₆ _ Bg Bm Cgg BI GJ Z S₀ hF hP hnum hN hell hU hBg hBm hC₁.le hCb hB hLb S hS hlist,?_,?_⟩
  · refine (Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hmonoM (Z i) (Z j) _ (by positivity)).trans ?_
    exact hPositive δ σ f φ a b back late sh ball' B C₁ Cb Kb γ₀ γf η₅ η₆ _ Bg Bm Cgg BI GJ Z S₀ hF hP hnum hN hell hU hBg hBm hCb hB hC₁ hLb S hS hlist
  · intro i hi
    refine (Finset.sum_le_sum fun j _=>div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmonoI (Z i) (Z j)) hU) hell.le).trans ?_
    exact hLast S₀ Z I' U ell m Λ _ hell hU hLb hP.base.rows hF.I_nn hm hratio i hi

set_option maxHeartbeats 1000000 in
theorem shell_variation_test_assembly (δ σ T pad Cdata cdata a₀ Csh ball C₁ : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a₀) (hCsh : 0 < Csh) (hball : 0 < ball) (hC₁ : 0 < C₁)
    (hSigned : VTSignedInput) (hPositive : VTPositiveInput) (hLast : VTLastInput) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ K : ℕ, ∀ (Cdel : ℝ) (Kdel : ℕ), 0 < Cdel → ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N →
    ∀ back late : Bool, ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let ell := shellEll δ N late sh.r
      let U := shellU δ N sh.r
      let m := shellMass δ N late sh.r
      let g := shellGradient δ N late sh f φ b
      let I := shellVisit δ N late sh.r ball φ b
      let M := shellTaylorCost δ N late sh ball φ b
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧
      ∀ Z ∈ G, ∃ S₀ : Finset (Fin N),
        ((N-S₀.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        (∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), I (Z i) (Z j)) ≤ C*logScale N^K*(1+m)) ∧
        ∀ S ⊆ S₀, ((S₀.card-S.card:ℕ):ℝ) ≤ Cdel*logScale N^Kdel*likelihoodScale δ N →
          let coef := coefficient δ σ back ell (B*(spacingD N)^2) f φ a b Z Finset.univ
          ((back = false) →
            |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), g (Z i) (Z j) (coef i).1| ≤
              likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ)) ∧
          (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), M (Z i) (Z j) (C₁*‖coef i‖/ell)) ≤
            likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ) ∧
          (∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i),
            U*I (Z i) (Z j)/ell) ≤ C*logScale N^K*(coreM δ N*avgTau δ N+(avgTau δ N)^2)) := by
  obtain ⟨Bg,Bm,Cgg,BI,hBg,hBm,hCgg,hBI,Nf,hFact⟩ :=
    vt_shell_facts δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh (max ball 8) (le_max_right _ _)
  obtain ⟨Nm,hMon⟩ :=
    shell_ball_mono δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball (max ball 8) hball (le_max_left _ _)
  obtain ⟨B,Cb,hB,hCb,Kb,hE⟩ :=
    vt11_events δ σ T pad Cdata cdata a₀ Csh (max ball 8) C₁ tuning ht hδ hδ' hσ hσ' ha hCsh (le_max_right _ _) hC₁
  obtain ⟨Nr,hRatio⟩ := shell_scale_ratios δ hδ hδ'
  refine ⟨B,Cb,hB,hCb,Kb,?_⟩
  intro Cdel Kdel hCdel
  obtain ⟨η₅,η₆,hη₅,hη₆,Ne,hE⟩ := hE Cdel Kdel hCdel
  obtain ⟨γ,hγ,Nn,hNum⟩ := numeric_profile δ hδ hδ' Bg Bm Cgg BI B C₁ Cb hBg.le hBm.le hCgg.le hBI.le hB.le hC₁.le hCb.le Kb η₅ η₆ hη₅ hη₆
  refine ⟨γ,hγ,Nf+Nm+Nr+Ne+Nn+2,?_⟩
  intro f hf φ hφ N hN hN2 a b ha hb hlen back late sh hsh
  have hsetting : ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh := ⟨hN2,hf,hφ,⟨ha.1.trans hb.1,hb.2⟩,hsh⟩
  have hv : VTSetting δ σ T pad Cdata cdata Csh tuning N f φ a b sh := ⟨hsetting,ha,hb,hlen⟩
  have hF := hFact N f φ b late sh (by omega) hsetting
  have hM := hMon N f φ b late sh (by omega) hsetting
  have hNum' := hNum N (by omega) late sh.r hsh.1 hsh.2.1 hsh.2.2.1
  obtain ⟨hU,hell,_,hRatio',_⟩ := hRatio N (by omega) late sh.r hsh.1 hsh.2.1
  obtain ⟨G,GJ,hG,hP⟩ := hE N f φ a b back late sh (by omega) hv
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨S₀,hP⟩ := hP Z hZ
  refine ⟨S₀,vt11_at_array δ σ f φ a b back late sh ball (max ball 8) B C₁ Cb Cdel Kb Kdel (δ/24) γ η₅ η₆ Bg Bm Cgg BI GJ Z S₀
    hF hP hNum' hN2 hell hU hBg.le hBm.le hCb.le hB.le hC₁ (mul_nonneg hCb.le (pow_nonneg (by linarith [StepRest.step_logScale_one_le hN2]) _))
    (fun z z'=>(hM z z').1) (fun z z' w hw=>by unfold costClamp;rw [max_eq_left hw];exact (hM z z').2 w hw)
    hRatio' hSigned hPositive hLast⟩

end RepulsiveChaos.VariationAssembly
