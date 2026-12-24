module
public import RepulsiveChaos.Step.Rest.PriceDirection
public import RepulsiveChaos.Step.Rest.PriceKernelConstruction
public import RepulsiveChaos.Step.Rest.PriceLaunchTransfer

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- GT7 in the approved pregeometry form, with uniform product-law tests
for every retained small-component list and both launch directions. -/
theorem edge_price_test_pregeometry (δ σ T pad Cd cd Cgeom : ℝ) (Kgeom : ℕ)
    (tuning : StepTuning) (htuning : tuning.Valid) (hgeom : 0<Cgeom)
    (hδ : 0<δ) (hδ' : δ≤1/100) (hσ : 0<σ) (hσ' : σ<δ/2)
    (B : ℝ) (hB : 0<B) (meshPower : ℕ) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cd cd f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀≤N → 2≤N → ∀ steps : Finset (ℝ × ℝ), steps.card≤N^meshPower → StepData tuning T N steps →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G⊆goodInitial δ σ ∧
        ∀ Z∈G,∀ ab∈steps,ab.2≤stopTime δ σ T B f Z →
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          ∀ S : Finset (Fin N), SmallStepPreGeometry s S Cgeom Kgeom →
          ∃ S' : Finset (Fin N), S'⊆S ∧ WholeComponents (physical s) s.a s.b (stepSide tuning N) S' ∧
            ((S.card-S'.card:ℕ):ℝ)≤C*logScale N^K*likelihoodScale δ N ∧ ∀ back : Bool,EdgePrices s S' back C K := by
  by_cases hCd : 0<Cd
  swap
  · exact ⟨1,1,by norm_num,by norm_num,34,0,fun f hf => (hCd hf.C_pos).elim⟩
  have hσ1 : σ<1 := by linarith
  let A := 2*(1+4*Cgeom)
  let M := 4374*Cd*ballVol^2
  let P := rhoBound Cd cd*ballVol*(1+4*Cgeom)^3
  have hA : 0<A := by unfold A;positivity
  have hM : 0≤M := by unfold M;positivity
  have hP : 0≤P := by unfold P;have hr : 0≤rhoBound Cd cd := rhoBound_nonneg hCd.le;have := ballVol_nonneg;positivity
  let CV := 800*M*A+20000*M^2*A^7*(1+P)
  let CB := CV+40000*M^2*A^6*(1+P)
  have hCV : 0≤CV := by unfold CV;positivity
  have hCB : 0≤CB := by unfold CB;positivity
  let Cdel := Cgeom*(2*Real.exp 1*CB+8*(B+5))
  let Csum := 2*Real.exp 1*CV+8*(B+5)*(25*Cgeom^2+625*Cgeom^3+625*Cgeom^4)
  let Cdir := 1+max Cdel Csum
  have hCdir : 1≤Cdir := by
    unfold Cdir
    have h : 0≤Cdel := by unfold Cdel;positivity
    linarith [le_max_left Cdel Csum]
  let C := 2*Cdir
  obtain ⟨Nb,hNb⟩ := price_bin_family δ hδ hδ' Cgeom Cd hgeom hCd
  obtain ⟨Ns,hNs⟩ := eventually_atTop.mp (((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2*Cd))
  obtain ⟨Nt,hTr⟩ := price_launch_transfer δ σ T pad Cd cd B hδ hδ' hσ hσ1 hB tuning meshPower
  refine ⟨C,1,by unfold C;linarith,by norm_num,34,max Nb (max Ns Nt),?_⟩
  intro f hf φ hφ N hN hN2 steps hcard hdata
  have hNb' := (le_max_left Nb (max Ns Nt)).trans hN
  have hNs' := (le_max_left Ns Nt).trans ((le_max_right Nb (max Ns Nt)).trans hN)
  have hNt' := (le_max_right Ns Nt).trans ((le_max_right Nb (max Ns Nt)).trans hN)
  obtain ⟨J,hJ,hBin⟩ := hNb N hNb' hN2
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hD := spacingD_pos (by omega : 0<N)
  have hsmall : 2*Cd*spacingD N≤coreRadius δ N/spacingD N := by
    have he : coreRadius δ N/spacingD N=(N:ℝ)^δ*spacingD N := by
      unfold coreRadius spacingD
      rw [← Real.rpow_sub hn,← Real.rpow_add hn];congr 1;ring
    exact (mul_le_mul_of_nonneg_right (hNs N hNs') hD.le).trans_eq he.symm
  let p := likelihoodScale δ N
  let L := logScale N
  let D := spacingD N
  let n := ⌈(B+4)*p⌉₊
  have hL := step_logScale_one_le hN2
  let launch := fun ab : ℝ × ℝ => fun back : Bool => if back then ab.2 else ab.1
  have hLaunch (ab : ℝ × ℝ) (hab : ab∈steps) (back : Bool) : launch ab back∈Icc ab.1 ab.2 := by
    unfold launch;split_ifs
    · exact ⟨(hdata ab hab).2.1.1,le_rfl⟩
    · exact ⟨le_rfl,(hdata ab hab).2.1.1⟩
  have hLaunchT (ab : ℝ × ℝ) (hab : ab∈steps) (back : Bool) : launch ab back∈Icc 0 T :=
    ⟨(hdata ab hab).1.1.trans (hLaunch ab hab back).1,(hLaunch ab hab back).2.trans (hdata ab hab).2.1.2⟩
  have hLen (ab : ℝ × ℝ) (hab : ab∈steps) : ab.2-ab.1≤D := by
    refine (hdata ab hab).2.2.trans ?_
    unfold stepLength stepSide
    exact (mul_le_of_le_one_left (mul_nonneg htuning.1.le hD.le) htuning.2.2.2.1).trans
      (mul_le_of_le_one_left hD.le htuning.2.1)
  have hK (ab : ℝ × ℝ) (hab : ab∈steps) (back : Bool) :=
    price_kernel_data hf hφ δ N J hN2 Cgeom A ab.1 ab.2 (launch ab back) hgeom hA
      (hdata ab hab).1 (hdata ab hab).2.1 (hLaunch ab hab back) (hLen ab hab) hsmall
  choose kernel hsym hHit hW using hK
  have hG (ab : ℝ × ℝ) (hab : ab∈steps) (back : Bool) : ∃ G : Set (Config N), MeasurableSet G ∧
      productLaw f (launch ab back) N Gᶜ≤ENNReal.ofReal (Real.exp (-(B+3)*p)) ∧
      ∀ Z∈G,
      TupleBudget priceSupport (fun a => priceValue δ N A (kernel ab hab back).U (kernel ab hab back).W a Z) (CV*L^14*D) n 4 ∧
      TupleBudget priceSupport (fun a => priceBadFlag δ N A (kernel ab hab back).U (kernel ab hab back).W a Z) (CB*L^33*p) n 4 := by
    haveI := (markLaw_facts hf (launch ab back) (stop_padded hf (hLaunchT ab hab back))).1
    exact price_product_budgets δ hδ hδ' N J hN2 hJ A M P B hA.le hM hP hB _ (kernel ab hab back)
  choose G hGm hGp hGtest using hG
  let G' (ab : ℝ × ℝ) (back : Bool) : Set (Config N) := if hab : ab∈steps then G ab hab back else univ
  have hG'm (ab : ℝ × ℝ) (hab : ab∈steps) (back : Bool) : MeasurableSet (G' ab back) := by unfold G';rw [dif_pos hab];exact hGm ab hab back
  have hG'p (ab : ℝ × ℝ) (hab : ab∈steps) (back : Bool) :
      productLaw f (launch ab back) N (G' ab back)ᶜ≤ENNReal.ofReal (Real.exp (-(B+3)*p)) := by
    unfold G';rw [dif_pos hab];exact hGp ab hab back
  obtain ⟨G₀,hG₀,hLaunchGood⟩ := hTr f hf N hNt' hN2 steps hcard hdata G' hG'm hG'p
  have hG'₀ := sampleGood_inter_goodInitial (show 1≤N by omega) hσ hσ1 hf hG₀
  refine ⟨G₀∩goodInitial δ σ,⟨hG'₀.1,hG'₀.2.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (show 2≤C by unfold C;linarith) (Real.exp_pos _).le))⟩,inter_subset_right,?_⟩
  intro Z hZ ab hab hstop
  let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
  obtain ⟨ha,hb,hlen⟩ := hdata ab hab
  have hs : s.Valid T pad Cd cd := ⟨hN2,hδ,hδ',hσ,hσ',htuning,hf,hφ,hZ.2,ha,hb,hlen⟩
  have hdirection (back : Bool) (S : Finset (Fin N)) (hS : SmallStepPreGeometry s S Cgeom Kgeom) :
      ∃ S' : Finset (Fin N), S'⊆S ∧ WholeComponents (physical s) s.a s.b (stepSide tuning N) S' ∧
        ((S.card-S'.card:ℕ):ℝ)≤Cdir*L^34*p ∧ EdgePrices s S' back Cdir 34 := by
    let Kdata := kernel ab hab back
    have hgood := hLaunchGood Z hZ.1 ab hab hstop back
    change particleFlow δ σ (launch ab back) Z∈G' ab back at hgood
    unfold G' at hgood
    rw [dif_pos hab] at hgood
    obtain ⟨hV,hF⟩ := hGtest ab hab back _ hgood
    have hbin (e : EdgeLabel N) (he : e∈internalEdges s S) : ∃ k,EdgeBinWitness s A Kdata.U back e k :=
      price_edge_witness T pad Cd cd s hs S Cgeom Kgeom hgeom hS A (le_rfl) Kdata.U back hBin (hHit ab hab back) e he
    exact edge_prices_direction T pad Cd cd s hs S Cgeom Kgeom hgeom hS A Kdata.U Kdata.W
      (hsym ab hab back) Kdata.U_range Kdata.W_range (hW ab hab back) back hJ B CV CB hB hCV hCB hbin hV hF
  change ∀ S : Finset (Fin N), SmallStepPreGeometry s S Cgeom Kgeom → _
  intro S hS
  obtain ⟨S₁,hsub₁,hwhole₁,hcount₁,hprice₁⟩ := hdirection false S hS
  have hpre₁ := pregeometry_restrict s S S₁ Cgeom Kgeom hsub₁ hwhole₁ hS
  obtain ⟨S₂,hsub₂,hwhole₂,hcount₂,hprice₂⟩ := hdirection true S₁ hpre₁
  refine ⟨S₂,hsub₂.trans hsub₁,hwhole₂,?_,?_⟩
  · have hc₁ := Finset.card_le_card hsub₁
    have hc₂ := Finset.card_le_card hsub₂
    have he : S.card-S₂.card=(S.card-S₁.card)+(S₁.card-S₂.card) := by omega
    rw [he,Nat.cast_add]
    exact (add_le_add hcount₁ hcount₂).trans_eq (by unfold C;ring)
  · intro back
    have hmono : Cdir≤C := by unfold C;linarith
    apply edge_prices_mono s S₂ back hL hmono le_rfl (by linarith)
    cases back
    · exact edge_prices_restrict s S₁ S₂ false Cdir 34 hsub₂ hprice₁
    · exact hprice₂

end RepulsiveChaos.StepRest
