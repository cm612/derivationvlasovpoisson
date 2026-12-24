module
public import RepulsiveChaos.Final.Proofs.StoppedIntegral

@[expose] public section
namespace RepulsiveChaos.FinalProofs
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

/-- Precisely the I:main input furnished by inner_primitive_comparison. -/
def InnerPrimitiveInput (δ σ T pad Cdata cdata : ℝ)
    {α : Type} (valid : α → Prop)
    (sizeOK : ∀ N : ℕ, α → ℝ → Config N → ℝ → Prop)
    (work : ∀ N : ℕ, (ℝ → ℝ) → ℝ → α → (ℝ → Phase → ℝ) →
      (ℝ → ℝ → Phase → Phase) → Config N → ℝ) : Prop :=
  ∀ (χ : ℝ → ℝ), RadialCutoff χ →
    ∃ tuning : α, valid tuning ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
      ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ mesh : Finset ℝ, mesh.card ≤ N^meshPower →
      (∀ t ∈ mesh, t ∈ Icc 0 T) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧ ∀ Z ∈ G,
        ∀ t ∈ mesh, t ≤ stopTime δ σ T B f Z →
          sizeOK N tuning C Z t ∧
          IntegrableOn (fun u => scoreSum f (nearForce χ δ σ N) u
            (particleFlow δ σ u Z)) (Icc 0 t) volume ∧
          |(∫ u in Icc 0 t, scoreSum f (nearForce χ δ σ N) u
            (particleFlow δ σ u Z))-work N χ t tuning f φ Z| ≤
            likelihoodScale δ N*(N:ℝ)^(-γ)

/-- Precisely the B9 input furnished by large_work_test. -/
def LargeWorkInput (δ σ T pad Cdata cdata : ℝ)
    {α : Type} (valid : α → Prop)
    (sizeOK : ∀ N : ℕ, α → ℝ → Config N → ℝ → Prop)
    (work : ∀ N : ℕ, (ℝ → ℝ) → ℝ → α → (ℝ → Phase → ℝ) →
      (ℝ → ℝ → Phase → Phase) → Config N → ℝ) : Prop :=
  ∀ (B Csize : ℝ) (meshPower : ℕ) (χ : ℝ → ℝ), RadialCutoff χ →
    ∀ (tuning : α), valid tuning → 0 < B → 0 < Csize →
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ mesh : Finset ℝ, mesh.card ≤ N^meshPower → (∀ t ∈ mesh, t ∈ Icc 0 T) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
      G ⊆ goodInitial δ σ ∧
      ∀ Z ∈ G, ∀ t ∈ mesh, t ≤ stopTime δ σ T B f Z →
        sizeOK N tuning Csize Z t →
        |work N χ t tuning f φ Z| ≤ C*likelihoodScale δ N*(N:ℝ)^(-γ)

theorem likelihood_stop_removed_of_tests (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    {α : Type} (valid : α → Prop)
    (sizeOK : ∀ N : ℕ, α → ℝ → Config N → ℝ → Prop)
    (work : ∀ N : ℕ, (ℝ → ℝ) → ℝ → α → (ℝ → Phase → ℝ) →
      (ℝ → ℝ → Phase → Phase) → Config N → ℝ)
    (hInnerInput : InnerPrimitiveInput δ σ T pad Cdata cdata valid sizeOK work)
    (hLargeInput : LargeWorkInput δ σ T pad Cdata cdata valid sizeOK work) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        MeasurableSet (likelihoodBad (N := N) δ σ T C f) ∧
        productLaw f 0 N (likelihoodBad δ σ T C f) ≤
          ENNReal.ofReal (C*Real.exp (-c*likelihoodScale δ N)) := by
  have hσ1 : σ < 1 := by linarith
  obtain ⟨χ,hχ⟩ := radialCutoff_exists
  obtain ⟨Cext,hCext,hExt⟩ := exterior_integral δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  obtain ⟨B0,hB0,hFTC⟩ := likelihood_integral_formula δ σ T pad Cdata cdata hδ hδ' hσ hσ1
  obtain ⟨L0,hL0,hLip⟩ := likelihood_lipschitz δ σ T pad Cdata cdata hδ hδ' hσ hσ1
  let A := (3+Cext*max 0 T)*(1+Cext*max 0 T)*Real.exp (Cext*max 0 T)
  let B := A+1
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨CB,cB,γB,hCB,hcB,hγB,NB,hBGood⟩ := hExt B hB
  obtain ⟨tuning,htuning,hInner⟩ := hInnerInput χ hχ
  obtain ⟨CI,cI,γI,hCI,hcI,hγI,NI,hIGood⟩ := hInner B hB 5
  obtain ⟨CL,cL,γL,hCL,hcL,hγL,NL,hLGood⟩ :=
    hLargeInput B CI 5 χ hχ tuning htuning hB hCI
  let r := min γI γL/2
  let γ := min γB r
  have hr : 0 < r := by unfold r; exact div_pos (lt_min hγI hγL) (by norm_num)
  have hγ : 0 < γ := lt_min hγB hr
  obtain ⟨NS,hStop⟩ := stopped_integral_inequality δ σ T pad Cdata cdata Cext B0 L0
    hδ hδ' hσ hσ' CB γ hCB hγ hCext.le
  obtain ⟨NM,hNM⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually_ge_atTop (T+1))
  obtain ⟨NR,hNR⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1+CL))
  let C := max A (CB+CI+CL)
  let c := min cB (min cI cL)
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  have hc : 0 < c := lt_min hcB (lt_min hcI hcL)
  refine ⟨C,c,hC,hc,max NB (max NI (max NL (max NS (max NM NR)))),?_⟩
  intro f hf N hN hN2
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNreal : 1 ≤ (N:ℝ) := by exact_mod_cast hN1
  let p := likelihoodScale δ N
  have hp : 0 < p := Real.rpow_pos_of_pos hNpos _
  have hT := hf.T_pos.le
  have hAeq : A = (3+Cext*T)*(1+Cext*T)*Real.exp (Cext*T) := by
    unfold A; rw [max_eq_right hT]
  have hAB : (3+Cext*T)*(1+Cext*T)*Real.exp (Cext*T) < B := by
    rw [← hAeq]; unfold B; linarith
  obtain ⟨φ,hφ⟩ := transportsReference_exists hf
  obtain ⟨mesh,hmesh,hcard,_,hclose⟩ := stop_grid T hT N hN2 (hNM N (by omega))
  obtain ⟨GB,hGB,hGBgood,hBTest⟩ := hBGood f hf N (by omega) hN2
  obtain ⟨GI,hGI,hGIgood,hITest⟩ := hIGood f hf φ hφ N (by omega) hN2 mesh hcard hmesh
  obtain ⟨Glarge,hGL,hGLgood,hLTest⟩ := hLGood f hf φ hφ N (by omega) hN2 mesh hcard hmesh
  let G := GB ∩ (GI ∩ Glarge)
  have hG : SampleGood δ c (CB+(CI+CL)) (productLaw f 0 N) G :=
    outer_sampleGood_inter hCB.le (add_nonneg hCI.le hCL.le) hp.le hGB
      (outer_sampleGood_inter hCI.le hCL.le hp.le hGI hGL)
  have hnri : r+r ≤ γI := by unfold r; linarith [min_le_left γI γL]
  have hnrl : r+r ≤ γL := by unfold r; linarith [min_le_right γI γL]
  have hγr : γ ≤ r := min_le_right _ _
  have hNR' : 1+CL ≤ (N:ℝ)^r := hNR N (by omega)
  have hpowerI : (N:ℝ)^(-γI) ≤ (N:ℝ)^(-γ-r) :=
    Real.rpow_le_rpow_of_exponent_le hNreal (by linarith)
  have hpowerL : (N:ℝ)^(-γL) ≤ (N:ℝ)^(-γ-r) :=
    Real.rpow_le_rpow_of_exponent_le hNreal (by linarith)
  have hcombine : p*(N:ℝ)^(-γI)+CL*p*(N:ℝ)^(-γL) ≤ p*(N:ℝ)^(-γ) := by
    calc
      _ ≤ p*(N:ℝ)^(-γ-r)+CL*p*(N:ℝ)^(-γ-r) :=
        add_le_add (mul_le_mul_of_nonneg_left hpowerI hp.le)
          (mul_le_mul_of_nonneg_left hpowerL (by positivity))
      _ = (1+CL)*p*(N:ℝ)^(-γ)*(N:ℝ)^(-r) := by
        rw [show -γ-r=(-γ)+(-r) by ring,Real.rpow_add hNpos]; ring
      _ ≤ (N:ℝ)^r*p*(N:ℝ)^(-γ)*(N:ℝ)^(-r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNR' hp.le)
          (by positivity)) (by positivity)
      _ = _ := by
        rw [Real.rpow_neg hNpos.le r]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hNpos r)]
  have hσstop := stopTime_facts δ σ T pad Cdata cdata B hδ hδ' hσ hσ1 hB hf N hN1
  have hcont := (stop_likelihood_regular (δ:=δ) hf hN1 hσ hσ1).2.1
  have hGoodBound (Z : Config N) (hZ : Z ∈ G) :
      ∀ t ∈ Icc 0 T, |likelihood δ σ f t Z| ≤ A*p := by
    have hZgood := hGBgood hZ.1
    let τ := stopTime δ σ T B f Z
    have hτ : τ ∈ Icc 0 T := hσstop.2.1 Z
    have hin : ∀ t ∈ Icc 0 τ,
        |likelihood δ σ f t Z| ≤ (3+Cext*T)*p+
          Cext*∫ u in Icc 0 t,max 0 (likelihood δ σ f u Z) := by
      apply hStop f hf N (by omega) hN2 χ hχ Z hZgood τ hτ mesh hmesh hclose
      · intro t ht
        obtain ⟨hInt,hEst⟩ := hBTest Z hZ.1 t ht
        refine ⟨hInt,hEst.trans ?_⟩
        exact add_le_add (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hNreal (neg_le_neg (min_le_left γB r)))
          (mul_nonneg hCB.le hp.le)) le_rfl
      · intro s hs hsτ
        obtain ⟨hsize,hInt,hEst⟩ := hITest Z hZ.2.1 s hs hsτ
        have hLarge := hLTest Z hZ.2.2 s hs hsτ hsize
        refine ⟨hInt,?_⟩
        have hh := abs_add_le ((∫ u in Icc 0 s,scoreSum f (nearForce χ δ σ N) u
          (particleFlow δ σ u Z))-work N χ s tuning f φ Z) (work N χ s tuning f φ Z)
        rw [sub_add_cancel] at hh
        exact hh.trans ((add_le_add hEst hLarge).trans hcombine)
      · exact fun t ht s hs => hLip f hf N hN1 Z hZgood s hs t ht
      · exact fun χ' hχ' t ht => hFTC χ' hχ' f hf N hN1 Z hZgood t ht
    have hh := abstract_stop_bound (fun t => likelihood δ σ f t Z) T τ p (3+Cext*T) Cext B hT hp
      (by positivity) hCext.le (hcont Z) hτ (hσstop.2.2.2 Z) hin hAB
    simpa only [hAeq] using hh.2
  refine ⟨likelihoodBad_measurable δ σ T pad Cdata cdata C hσ hσ1 hf hN1,?_⟩
  have hsub : likelihoodBad (N:=N) δ σ T C f ⊆ Gᶜ := by
    rintro Z ⟨t,ht,hbad⟩ hZ
    exact (not_lt_of_ge ((hGoodBound Z hZ t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)) hbad)
  have hCsum : CB+(CI+CL) ≤ C := by unfold C; linarith [le_max_right A (CB+CI+CL)]
  exact (measure_mono hsub).trans (hG.2.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hCsum (Real.exp_nonneg _))))

end RepulsiveChaos.FinalProofs
