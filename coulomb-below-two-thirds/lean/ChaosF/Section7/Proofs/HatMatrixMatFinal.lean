module
public import ChaosF.Section7.Proofs.HatMatrixMat

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000 in
/-- Exact three preceding translated clauses, in the common witness
format of hat_tests. This is a library interface, not a new hypothesis
in the frozen statement. -/
def HatMatrixPriorLaw (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ a Cl : ℝ) (ml : ℕ) (χ : ℝ→ℝ) : Prop :=
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N), N₀≤N→
      F.Setup L.I.a P Bs T pad Cf cf N→OutRestart P F L (Cl*logScale N^ml)→
      F.OffGood N L.I.a a fun Zh ξ=>
        let Z := shift Zh ξ
        let y := hatMatrixY F L χ (Zh,ξ)
        ∀ S₀ : Finset (Fin N),L.I.Prices F.E false (Cl*logScale N^ml) S₀ Z→
          (∀ i,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l))≤Cl*logScale N^ml)→
          RList F L false Z (Cl*logScale N^ml) S₀→
          ∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
            ∀ S⊆S₀\O,HatMatrixPrior F L Z y κ (C*logScale N^m) S₀ S

set_option maxHeartbeats 750000 in
/-- The exact translated mat field on the law of hat_tests.
Only the three preceding library clauses, which are W1's separate
assignments, are passed as a theorem input. -/
theorem hat_matrix_mat_of_prior (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a Cl Ct : ℝ) (ml mt : ℕ) (hκ : 1≤κ) (ha : 0<a)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (hprior : HatMatrixPriorLaw P Bs T pad Cf cf κ (a+1) Cl ml χ) :
    ∃ C c : ℝ,0<C ∧ 0<c ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N),N₀≤N→
      F.Setup L.I.a P Bs T pad Cf cf N→OutRestart P F L (Cl*logScale N^ml)→
      F.OffGood N L.I.a a fun Zh ξ=>
        let Z := shift Zh ξ
        let y := fun i j t=>ypos F L false Z i j t+if F.mult L.I.a Z i j=0 then 0 else Qhat F L χ Zh Z i j t
        ∀ S₀ : Finset (Fin N),L.I.Prices F.E false (Cl*logScale N^ml) S₀ Z→
          (∀ i,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l))≤Cl*logScale N^ml)→
          RList F L false Z (Cl*logScale N^ml) S₀→
          ∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
          ∀ S⊆S₀\O,∀ z∈Icc (F.E.ε N) (scRho N),∀ sl : Fin N→ℝ,DevBound F L false Z (Ct*logScale N^mt) S₀ sl→
            ∑ i∈S,∑ j∈S.erase i,Ww F L false Z y κ z (Icc L.I.b L.T') i j*
              ∑ k∈(S.erase i).erase j,Tw F L false Z (Icc F.α F.θ) i k*(matT F L false Z L.I.d S₀ sl i+matT F L false Z L.I.d S₀ sl k)≤
              (C*logScale N^m)*(N*scTau N^3*(L.I.h^3*(charge N/L.I.d^3)*(L.I.h+a0 L.I.d N)))+tiny L c/scTau N := by
  obtain ⟨Cp,hCp,mp,Np,hp⟩ := hprior
  obtain ⟨Cm,hCm,mm,Nm,hm⟩ := hat_matrix_mat_with_prior P hP Bs T pad Cf cf κ (a+1) Cl Ct Cp ml mt mp hκ (by linarith) hCp χ hχ
  let C := Cm+Cp
  have hC : 0<C := by unfold C; positivity
  let m := mm+mp
  refine ⟨C,1/10000,hC,by norm_num,m,Np+Nm,?_⟩
  intro F N L hN hF hOut
  have hlog := prc_logScale_ge_one hF.two
  have hpp : 1≤likelihoodScale N := (tut_log_le_p N (by have := hF.two; omega)).2
  refine arr_hat_mono (arr_hat_inter hpp (hm F N L (by omega) hF hOut) (hp F N L (by omega) hF hOut)) ?_
  intro Zh ξ h Z y S₀ hprice hcap hRList
  obtain ⟨Om,hOm,hMat⟩ := h.1 S₀ hprice hcap hRList
  obtain ⟨Op,hOp,hPrior⟩ := h.2 S₀ hprice hcap hRList
  let O := Om∪Op
  have hcM : Cm*logScale N^mm≤Cm*logScale N^m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (by unfold m; omega)) hCm.le
  have hcP : Cp*logScale N^mp≤Cp*logScale N^m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (by unfold m; omega)) hCp.le
  refine ⟨O,?_,?_⟩
  · have hcard : (O.card:ℝ)≤(Om.card:ℝ)+Op.card := by exact_mod_cast Finset.card_union_le _ _
    exact hcard.trans ((add_le_add hOm hOp).trans (by rw [←add_mul]; apply mul_le_mul_of_nonneg_right _ (by linarith); unfold C; rw [add_mul]; exact add_le_add hcM hcP))
  intro S hS z hz sl hsl
  have hSm : S⊆S₀\Om := fun i hi=>Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hS hi)).1,
    fun h=>(Finset.mem_sdiff.mp (hS hi)).2 (Finset.mem_union_left _ h)⟩
  have hSp : S⊆S₀\Op := fun i hi=>Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hS hi)).1,
    fun h=>(Finset.mem_sdiff.mp (hS hi)).2 (Finset.mem_union_right _ h)⟩
  have H := hMat S hSm (hPrior S hSp) z hz sl hsl
  have hL := hOut.1
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
  have hh := ht.trans_le hth
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide) hF.two)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hN₀ _
  have hM := (matrix_cap_bounds hF.two L hL.level).1
  have ha0 : 0≤a0 L.I.d N := by unfold a0 scD likelihoodScale charge; positivity
  have hcMC : Cm*logScale N^mm≤C*logScale N^m := hcM.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity))
  exact H.trans (add_le_add (mul_le_mul_of_nonneg_right hcMC (by positivity [show 0≤charge N/L.I.d^3 from zero_le_one.trans hM])) le_rfl)

end ChaosF.Proofs
