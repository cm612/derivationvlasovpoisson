module
public import ChaosF.Section7.Proofs.W1HatNearEventAll
public import ChaosF.Section7.Proofs.W1HatPropFromEvents
public import ChaosF.Section7.Proofs.W1HatMonotone
public import ChaosF.Section7.Proofs.W1NearFinishArray

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical

/-- The unchanged tests and the translated visit/tube estimates
are the shared inputs to the deterministic propagation clauses. -/
def w1HatNearInputs (κ : ℝ) : W1HatQuery :=
  fun F L Z Y _ A _ _ S=>Visits F L false Z Y κ A S ∧ Tubes F L false Z Y κ A S ∧
    (∀ i∈S,‖(Z i).1‖≤logScale L.nn^2) ∧
    ∃ S',S⊆S'∧F.Coarse L.I.a Z 20 A S'

/-- The hatted class deletion is expanded only through the
unchanged past-price list. All other deletions are united with it
before selecting any retained list. -/
theorem w1_hat_near_ready_from_tests (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) (hκ : 1≤κ) (ha : 0<a)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (hInputs : w1HatOn P Bs T pad Cf cf χ (a+1) Cl ml Ct mt (w1HatNearInputs κ)) :
    w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt
      (fun F L Z Y _ A _ S₀ S=>w1HatNearReady F L Z Y κ pad Cf A S₀ S) := by
  obtain ⟨Ne,hset⟩ := w1_near_setup P Bs T pad Cf cf κ
  obtain ⟨Ce,hCe,me,N₁,he⟩ := w1_hat_near_event_all P hP Bs T pad Cf cf κ (a+1) hκ (by linarith) χ hχ
  obtain ⟨Ci,c,hCi,hc,mi,N₂,hi⟩ := hInputs
  obtain ⟨Nlog,hlogbox⟩ := pth_log_small 1 3 2 (by norm_num)
  let B := 1+|Cl|+Ce+Ci
  let r := 2+ml+me+mi
  let C := 4*B^2
  let m := 2*r+1
  have hB : 1≤B := by unfold B; linarith [abs_nonneg Cl]
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,c,hC,hc,m,Ne+N₁+N₂+Nlog+200,?_⟩
  intro F N L hn hF hOut
  obtain ⟨K,s,hSet⟩ := hset F N L false _ (by omega) hF hOut.1
  let Λ := Cl*logScale N^ml
  let M := B*logScale N^r
  let A := C*logScale N^m
  have hLog : 1≤logScale N := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  have hlik : 1≤likelihoodScale N := (tut_log_le_p N (by omega)).2
  have hM : 1≤M := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hLog)
  have hdom (X : ℝ) (k : ℕ) (hX : 0≤X) (hXB : X≤B) (hk : k≤r) : X*logScale N^k≤M :=
    mul_le_mul hXB (pow_le_pow_right₀ hLog hk) (by positivity) (by positivity)
  have hCeM := hdom Ce me hCe.le (by unfold B; linarith [abs_nonneg Cl]) (by unfold r; omega)
  have hCiM := hdom Ci mi hCi.le (by unfold B; linarith [abs_nonneg Cl]) (by unfold r; omega)
  have hΛM : Λ≤M := (mul_le_mul_of_nonneg_right (le_abs_self Cl) (by positivity)).trans
    (hdom |Cl| ml (abs_nonneg _) (by unfold B; linarith [abs_nonneg Cl]) (by unfold r; omega))
  have hM2A : 4*M^2*logScale N=A := by
    change 4*(B*logScale N^r)^2*logScale N = 4*B^2*logScale N^(2*r+1)
    rw [show 2*r+1=r*2+1 by omega, pow_add _ (r*2) 1, pow_mul, pow_one, mul_pow]
    ring
  have hMA : M≤A := by rw [←hM2A]; nlinarith [mul_le_mul_of_nonneg_left hLog (by positivity : 0≤4*M^2)]
  have hPA : M*logScale N≤A := by rw [←hM2A]; gcongr; nlinarith
  have hcardA : (3+M)*M≤A := by
    rw [←hM2A]
    exact (by nlinarith : (3+M)*M≤4*M^2).trans (le_mul_of_one_le_right (by positivity) hLog)
  have H := he F N L K s (by omega) hF hOut hSet.grid hSet.hs1 hSet.hs4 hSet.hh hSet.hd hSet.hε
  have I := hi F N L (by omega) hF hOut
  obtain ⟨G,hG,hgood,Gh,hGh,hGhprob,hconf⟩ := current_offgood_and hlik H I
  refine ⟨G,hG,?_,Gh,hGh,hGhprob,hconf⟩
  intro p hp
  dsimp only
  intro S₀ hPr hrow
  let Z := shift p.1 p.2
  let Y := w1HatY F L χ p.1 Z
  obtain ⟨⟨Oe,hOe,hE,henc⟩,hInput⟩ := hgood p hp
  obtain ⟨Oi,hOi,hI⟩ := hInput S₀ hPr hrow
  have hΛ₀ : 0≤Λ := w1_near_price_const_nonneg F L Λ hOut.1 hSet.hh.le (by omega)
  obtain ⟨Oe',hOe',hOeRel⟩ := mkt_removal F L false Z S₀ Oe Λ hΛ₀ hPr.degree
  let O := (Oe∪Oe')∪Oi
  have hOeO : Oe⊆O := fun _ hi=>mem_union_left _ (mem_union_left _ hi)
  have hOe'O : Oe'⊆O := fun _ hi=>mem_union_left _ (mem_union_right _ hi)
  have hOiO : Oi⊆O := fun _ hi=>mem_union_right _ hi
  have hOeM := hOe.trans (mul_le_mul_of_nonneg_right hCeM (by positivity))
  have hOiM := hOi.trans (mul_le_mul_of_nonneg_right hCiM (by positivity))
  have hOe'M : (Oe'.card:ℝ)≤(1+M)*(M*likelihoodScale N) :=
    hOe'.trans (mul_le_mul (by linarith) hOeM (Nat.cast_nonneg _) (by positivity))
  have hcardO := w1_hat_past_union_budget Oe Oe' Oi M (likelihoodScale N) (logScale N)
    hM (zero_le_one.trans hlik) hLog hOeM hOiM hOe'M
  refine ⟨O,hcardO.trans_eq (by rw [hM2A]),?_⟩
  intro S hS
  have hsub : S⊆S₀ := fun i hi=>(mem_sdiff.mp (hS hi)).1
  have hSO (i : Fin N) (hi : i∈S) : i∉O := (mem_sdiff.mp (hS hi)).2
  have hSOe (i : Fin N) (hi : i∈S) : i∉Oe := fun h=>hSO i hi (hOeO h)
  obtain ⟨hV,hT,hPos,S',hSS',hCo⟩ := hI S (fun i hi=>mem_sdiff.mpr ⟨hsub hi,fun h=>hSO i hi (hOiO h)⟩)
  have hPrA := current_prices_mono L.I F.E false S₀ Z Λ A (hΛM.trans hMA) hSet.hh.le hPr
  have hbox : logScale N^2≤(N:ℝ)^3 := by
    have hb := hlogbox N (by omega)
    rw [one_mul,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at hb
    have H := (div_le_iff₀ (pow_pos (by exact_mod_cast (show 0<N by omega)) 3)).mp hb
    nlinarith only [H,show 0≤(N:ℝ)^3 by positivity]
  have hBound (i : Fin N) (hi : i∈S) : arr_Window.Bounded N (Z i) := by
    refine ⟨?_,hPr.speed i (hsub hi)⟩
    rw [Prod.norm_def]
    exact max_le ((hPos i hi).trans hbox) ((hPr.speed i (hsub hi)).trans hbox)
  have hPast := w1_near_past_budget F L false Z S₀ P Bs T pad Cf cf Λ hF hOut.1 hΛ₀ hPr
  have hsq : 0≤L.sq := Real.sqrt_nonneg _
  have hPast' : ∑ i∈S₀,∑ l∈S₀.erase i,bn F L false Z S₀ i l≤A*N*(4*L.sq) := by
    refine hPast.trans ?_
    have H : 2*Λ*logScale N≤4*A := by
      have H := mul_le_mul_of_nonneg_right hΛM (by positivity : 0≤logScale N)
      nlinarith
    exact (mul_le_mul_of_nonneg_right H (by positivity : 0≤(N:ℝ)*L.sq)).trans_eq (by ring)
  have ht0 := hSet.hh
  have hτ0 := hSet.hτ
  have hy (e : W1NearIndex K) : 0 < w1NearY N K e :=
    hSet.hR.trans_le (w1_near_yu_valid e hSet.hR hSet.hR2 hSet.hτ).1
  have hu (e : W1NearIndex K) : 0 < w1NearU N K e :=
    (w1_near_yu_valid e hSet.hR hSet.hR2 hSet.hτ).2.2.1
  have hw (f : W1NearIndex K) : 0 < w1NearW F L K f :=
    (w1_near_vw_valid F L f hSet.hε hSet.hh hSet.hd).2.1
  have hEA : W1HatNearEvent F L false Z Y K s κ A Oe := by
    have ha := hCeM.trans hMA
    refine ⟨?_ ,?_ ,?_⟩
    · intro e f W hW
      have hv := arr_tube_vol_nonneg (N := N) (hy e).le (w1NearU N K e)
      have hw₀ := hw f
      obtain ⟨hrow,hpair⟩ := hE.cat e f W hW
      exact ⟨hrow.trans (mul_le_mul_of_nonneg_right ha (by positivity)),fun k M hM hM'=>
        (hpair k M hM hM').trans (mul_le_mul_of_nonneg_right ha (by positivity))⟩
    · intro e f c hc z hz U hU hF D hD
      have hu₀ := hu e
      have hw₀ := hw f
      exact (hE.tree e f c hc z hz U hU hF D hD).trans (by gcongr <;> positivity)
    · intro f z hz U hU hF D hD
      have hw₀ := hw f
      exact (hE.triple f z hz U hU hF D hD).trans (by gcongr <;> positivity)
  exact ⟨hPrA,hBound,w1_hat_visits_mono hSet.hh.le (hCiM.trans hMA) hV,
    w1_hat_tubes_mono hSet.hh.le (hCiM.trans hMA) hT,hPast',⟨S',hSS',arr_coarse_mono (hCiM.trans hMA) hCo⟩,
    (fun z hz i j hi hj=>henc z hz i j (hSOe i hi) (hSOe j hj)),
    K,s,Oe,hSet,hEA,hSOe,fun i hi l hne=>hOeRel i l hne (fun h=>hSO i hi (hOe'O h))⟩

/-- Exact near field on the frozen hatted law, conditional only on
the other writers' shared visit/tube and ordinary survivor tests. -/
theorem w1_hat_near_field_from_tests (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) (hκ : 1≤κ) (ha : 0<a)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (hInputs : w1HatOn P Bs T pad Cf cf χ (a+1) Cl ml Ct mt (w1HatNearInputs κ)) :
    w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt
      (fun F L Z Y _ A _ S₀ S=>∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),
        ∑ i∈S,∑ j∈S.erase i,Ww F L false Z Y κ z (Icc L.I.b L.T') i j*
          ∑ k∈(S.erase i).erase j,Tw F L false Z (Icc F.α F.θ) i k*
            ∑ l∈((S₀.erase i).erase j).erase k,(bn F L false Z S₀ i l+bn F L false Z S₀ k l)≤
          A*(L.nn*scTau L.nn^3*L.sq)) := by
  exact w1_hat_near_from_events P Bs T pad Cf cf χ κ a Cl ml Ct mt (zero_le_one.trans hκ)
    (w1_hat_near_ready_from_tests P hP Bs T pad Cf cf κ a Cl ml Ct mt hκ ha χ hχ hInputs)

end ChaosF.Proofs
