module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.PriceColourGood
public import ChaosF.Section4.Proofs.PriceFinish
public import ChaosF.Section4.Proofs.PriceFinalScalars
public import ChaosF.Section4.Proofs.CappedTail

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000 in
/-- Positive-price product estimate, via two-colour conditional columns
and deterministic leave-one-out averaging of the exterior impulses. -/
theorem price_times_impulse_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ (D : Finset (Fin N)) (s : Fin N → Fin N → ℝ),
        (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        (∀ i j, ∀ t ∈ Icc I.a I.b, ‖I.extImp E χ I.d back Z ((Finset.univ.erase i).erase j) t i‖ ≤ s i j) ∧
        ∑ i ∈ Dᶜ, ∑ j ∈ (Dᶜ.erase i).filter (fun j => I.near E back (Z i) (Z j) ∧ I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) ≤ I.h / likelihoodScale N ∧
            I.h * I.pb E back (Z i) (Z j) / I.pr E back (Z i) (Z j) ≤ Omega (E.ε N) I.h N),
          I.h * I.pb E back (Z i) (Z j) / I.pr E back (Z i) (Z j) * (s i j + charge N * I.h) ≤ C * logScale N ^ m * (I.h * CPlus (E.ε N) I.h I.d N) := by
  classical
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,fun E hE => (hCf hE.data.C_pos).elim⟩
  by_cases hcf : 0<cf
  swap
  · exact ⟨1,one_pos,0,0,fun E hE => (hcf hE.data.c_pos).elim⟩
  obtain ⟨Ce,hCe,me,n₁,hext⟩ := price_exterior_tests χ hχ T pad Cf cf (a+6) (by linarith)
  obtain ⟨Cp,hCp,n₂,hprice⟩ := price_impulse_rows T pad Cf cf (a+6) (by linarith)
  obtain ⟨n₃,htail⟩ := capped_phase_tail T pad Cf cf (a+5) hCf hcf (by linarith)
  obtain ⟨n₄,hsm⟩ := ratio_small_steps Cf hCf
  obtain ⟨n₅,hbig⟩ := exists_nat_ge (32+2*Cf)
  obtain ⟨n₆,hbad⟩ := price_small_bad_fraction
  let K := 128*(256*coarseMassK Cf cf+8)
  have hK : 0≤K := by unfold K; have hc := coarseMassK_nonneg Cf cf hCf.le; positivity
  let C := 8*(2*K*(Ce+2)+(2*(Ce+6)+a+6)*(2*Ce+1)*Cp+12)+Ce+5+1
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,2*me+4,max 3 (max n₁ (max n₂ (max n₃ (max n₄ (max n₅ n₆))))),?_⟩
  intro E hE hT N hN hN2 I hI ht back
  have hN3 : 3≤N := by omega
  have ht' : I.InTime E.T := hT.symm ▸ ht
  have hIs : I.Scales := Or.inl hI
  obtain ⟨hh,hh1,hd,hdh,_⟩ := miss_step_scales I hN2 hIs
  have hd1 := hdh.trans hh1
  obtain ⟨hNh,hinv⟩ := price_inner_large I hN2 hI
  have hdN : (N:ℝ)⁻¹≤I.d := by simpa only [Real.rpow_neg_one] using capped_d_ge_inv I hN2 hIs
  have hlarge : 32+2*Cf≤(N:ℝ) := hbig.trans (by exact_mod_cast (show n₅≤N by omega))
  obtain ⟨he,_,_⟩ := price_core_range E hE hN2
  obtain ⟨hsm₁,hsm₂⟩ := hsm N (by omega) hN2 I hIs
  let L := logScale N
  let p := likelihoodScale N
  let Ω := Omega (E.ε N) I.h N
  let μ := RepulsiveChaos.markLaw E.f (I.from' back)
  let ν := productLaw E.f (I.from' back) N
  have hs := miss_padded hE ht' (miss_from_mem ht' back)
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData (I.from' back) hs).1
  have hν : ν=Measure.pi (fun _ : Fin N => μ) := rfl
  letI : IsProbabilityMeasure ν := hν ▸ inferInstance
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : 1≤p := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hL : 1≤L := eib_L_ge_one hN2
  have hLm : 1≤L^me := one_le_pow₀ hL
  obtain ⟨hΩ,hΩb⟩ := price_omega_range I E hE hN2 hIs
  obtain ⟨hUm,hUcap,hUsym,hUmean⟩ := price_impulse_cap_mean I E hE ht' hN2 hIs back
  let U := priceImpulseCap I E back
  let M := K*L*charge N*I.h^2
  have hM : 0≤M := by unfold M charge; positivity
  have hmean (z : Phase) : ∫ z',U z z' ∂μ≤M := by
    have hi : Integrable (U z) μ := Integrable.of_bound
      (hUm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable Ω
      (ae_of_all _ fun z' => by rw [Real.norm_eq_abs,abs_of_nonneg (hUcap z z').1]; exact (hUcap z z').2)
    have hm := hUmean z
    change (∫⁻ z',ENNReal.ofReal (U z z') ∂μ)≤ENNReal.ofReal M at hm
    rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z' => (hUcap z z').1)] at hm
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp hm
  let B := fun (c : Fin N → Bool) (Z : Config N) i => priceExtS I E χ I.d back (priceFirst c) Z i
  let A := fun c Z i => B c Z i+charge N*I.h
  have hB0 (c : Fin N → Bool) (Z : Config N) (i : Fin N) : 0≤B c Z i := price_ext_s_nonneg I E χ I.d back _ Z i
  have hq : 0≤charge N := by unfold charge; positivity
  have hA0 (c : Fin N → Bool) (Z : Config N) (i : Fin N) : 0≤A c Z i := add_nonneg (hB0 c Z i) (mul_nonneg hq hh.le)
  have hAm (c : Fin N → Bool) (i : Fin N) : Measurable (fun Z => A c Z i) :=
    (price_ext_s_meas I E hE ht' χ hχ I.d hd he back (priceFirst c) i).add_const _
  have hdep (c : Fin N → Bool) (Z Z' : Config N) (heq : ∀ i∈priceFirst c,Z i=Z' i)
      (i : Fin N) (hi : i∈priceFirst c) : A c Z i=A c Z' i := by
    unfold A B
    rw [price_ext_s_dep I E χ I.d back (priceFirst c) Z Z' heq i hi]
  let C₀ := (Ce+2)*L^me*Real.sqrt ((N:ℝ)*I.h)
  let V := (2*Ce+1)*Cp*L^(me+2)*Ω*I.h*(a0 I.d N+I.h)
  have hApos : 0≤a0 I.d N := by unfold a0 scD likelihoodScale charge; positivity
  have hC₀ : 0≤C₀ := by unfold C₀; positivity
  have hV : 0<V := by unfold V; positivity
  let r := 2*(Ce+6)*L^(me+2)*p+(a+6)*p
  let H := 2*(N:ℝ)*M*C₀+r*V
  let Dmax := (Ce+5)*L^(me+1)*p
  let dBound : ℕ := ⌈Dmax⌉₊
  have hDmax : 0≤Dmax := by unfold Dmax; positivity
  have hdBound : (dBound:ℝ) ≤ Dmax+1 := (Nat.ceil_lt_add_one hDmax).le
  have hlist := price_list_cost N dBound hN2 (Ce+5) (by positivity) (me+1) hdBound
  have hlist' : ((2*((N:ℝ)+1))^dBound)≤Real.exp (2*(Ce+6)*L^(me+2)*p) := by
    convert hlist using 2 <;> ring
  let εbad := Real.exp (-p)
  have hεbad : 0<εbad := Real.exp_pos _
  obtain ⟨Gcond,hGcondm,hGcondp,hGcond⟩ := price_colour_test μ U hUm Ω M (by linarith) hM hUcap hmean
    A hAm hA0 hdep C₀ V hC₀ hV r dBound εbad hεbad
  have hGcnd : SampleGood (a+5) 1 ν Gcond := by
    refine ⟨hGcondm,?_⟩
    rw [hν]
    refine hGcondp.trans (ENNReal.ofReal_le_ofReal ?_)
    change ((2*((N:ℝ)+1))^dBound)*Real.exp (-r)/εbad≤1*Real.exp (-(a+5)*p)
    calc
      _ ≤ Real.exp (2*(Ce+6)*L^(me+2)*p)*Real.exp (-r)/εbad := by gcongr
      _ = _ := by unfold εbad r; rw [←Real.exp_add,←Real.exp_sub,one_mul]; congr 1; ring
  obtain ⟨Gfull,hGfull,hFull⟩ := hext E hE hT N (by omega) hN2 I hI ht back univ
  choose Gc hGc hGcGood using (fun c : Fin N → Bool => hext E hE hT N (by omega) hN2 I hI ht back (priceFirst c))
  obtain ⟨Gfrac,hGfrac,hGfraction⟩ := price_exterior_fraction ν a Gc hGc
  obtain ⟨Gprice,hGprice,hPrice⟩ := hprice E hE hT N (by omega) hN2 I hIs ht back
  have hTail := htail E.f (hT ▸ hE.data) N (by omega) hN2 (I.from' back) (price_step_ends ht back).1
  let Gtail : Set (Config N) := {Z | ∀ i,‖Z i‖≤(N:ℝ)^3}
  have hweak (G : Set (Config N)) (hG : SampleGood (a+6) 1 ν G) : SampleGood (a+5) 1 ν G :=
    ⟨hG.1,hG.2.trans (ENNReal.ofReal_le_ofReal (by rw [one_mul,one_mul]; exact Real.exp_le_exp.mpr (by nlinarith)))⟩
  let Gs : Fin 5 → Set (Config N) := ![Gfull,Gprice,Gtail,Gcond,Gfrac]
  have hGs (k : Fin 5) : SampleGood (a+5) 1 ν (Gs k) := by
    fin_cases k
    · exact hweak _ hGfull
    · exact hweak _ hGprice
    · exact hweak Gtail (by simpa only [show a+5+1=a+6 by ring] using hTail)
    · exact hGcnd
    · exact hGfrac
  refine ⟨⋂ k,Gs k,price_five_events hN2 ν a Gs hGs,?_⟩
  intro Z hZ
  have hz (k : Fin 5) := Set.mem_iInter.mp hZ k
  obtain ⟨_,_,Dnear,hDnear,hnear⟩ := hFull Z (hz 0)
  obtain ⟨Dprice,hDprice,hrow⟩ := hPrice Z (hz 1)
  let D := Dnear∪Dprice
  have hD : (D.card:ℝ)≤Dmax := by
    have hcard : (D.card:ℝ)≤(Dnear.card:ℝ)+(Dprice.card:ℝ) := by exact_mod_cast card_union_le Dnear Dprice
    have h1 : Ce*L^me*p≤Ce*L^(me+1)*p := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hL) hCe.le) (by positivity)
    have h2 : 5*L*p≤5*L^(me+1)*p := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa only [pow_one] using (pow_le_pow_right₀ hL (show 1 ≤ me+1 by omega))) (by norm_num)) (by positivity)
    unfold Dmax
    linarith
  have hDbd : D.card≤dBound := by exact_mod_cast hD.trans (Nat.le_ceil Dmax)
  have hDnear' (i : Fin N) (hi : i∉D) : i∉Dnear := fun hh => hi (mem_union_left _ hh)
  have hDprice' (i : Fin N) (hi : i∉D) : i∉Dprice := fun hh => hi (mem_union_right _ hh)
  have hrows (j : Fin N) (_ : j∉D) : ∑ i∈Dᶜ,U (Z j) (Z i)≤Cp*L^2*Ω := by
    have hr := hrow (Z j) ((show Z∈Gtail from hz 2) j)
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => (hUcap _ _).1)).trans hr
    intro i hi
    exact mem_compl.mpr (hDprice' i (mem_compl.mp hi))
  let BadE := (univ : Finset (Fin N → Bool)).filter fun c => Z∉Gc c
  let BadC := (univ : Finset (Fin N → Bool)).filter fun c => ∃ D' : Finset (Fin N),D'.card≤dBound ∧ Z∈priceColourBad U A C₀ V H c D'
  let Bad := BadE∪BadC
  have hBE : (BadE.card:ℝ)<εbad*(2:ℝ)^N := by
    convert hGfraction Z (hz 4) using 3 <;> rfl
  have hBC : (BadC.card:ℝ)<εbad*(2:ℝ)^N := by
    convert hGcond Z (hz 3) using 3 <;> rfl
  have hBad : (Bad.card:ℝ)≤(2*εbad)*(2:ℝ)^N := by
    have hc : (Bad.card:ℝ)≤(BadE.card:ℝ)+(BadC.card:ℝ) := by exact_mod_cast card_union_le BadE BadC
    linarith
  have hgood (c : Fin N → Bool) (hc : c∉Bad) : priceColourCross (fun i j=>U (Z i) (Z j)) Dᶜ (fun c i=>A c Z i) c≤H := by
    have hce : Z∈Gc c := by
      by_contra hn
      exact hc (mem_union_left _ (mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    have hcc : Z∉priceColourBad U A C₀ V H c D := by
      intro hn
      exact hc (mem_union_right _ (mem_filter.mpr ⟨Finset.mem_univ _,⟨D,hDbd,hn⟩⟩))
    obtain ⟨h₂,hfar,_,_,_⟩ := hGcGood c Z hce
    obtain ⟨hsum,hcol⟩ := price_colour_good I E χ back Z D c Ce Cp me hN2 hh hh1 hd hd1 hNh hCe hCp hΩ hUcap hUsym hrows h₂ hfar
      (fun i hi => hnear i (hDnear' i hi) (priceFirst c))
    by_contra h
    apply hcc
    exact ⟨hsum,hcol,(not_le.mp h).le⟩
  have hH : 0≤H := by unfold H r; positivity
  obtain ⟨s,hs,hbound⟩ := price_finish_at I E hE ht' hN3 hh hh1 hd hdN hlarge he hsm₁ hsm₂ χ hχ back Z D Bad H hH hΩb hUcap hBad hgood
  refine ⟨D,s,?_,hs,hbound.trans ?_⟩
  · have h1 : Dmax≤C*L^(2*me+4)*p := by
      have hC' : Ce+5≤C := by
        unfold C
        have h₀ : 0≤8*(2*K*(Ce+2)+(2*(Ce+6)+a+6)*(2*Ce+1)*Cp+12) := by positivity
        linarith
      unfold Dmax
      exact mul_le_mul_of_nonneg_right (mul_le_mul hC' (pow_le_pow_right₀ hL (by omega)) (by positivity) hC.le) (by positivity)
    exact hD.trans h1
  · exact price_final_scalar I E hN2 hh hh1 hd hNh hinv (hbad N (by omega) hN2) a Ce Cp K ha hCe hCp hK me hΩ
end ChaosF.Proofs
