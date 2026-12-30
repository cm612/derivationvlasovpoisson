module

public import ChaosF.Section7.Proofs.ArrExtMark
public import ChaosF.Section7.Proofs.StgBdyZ
public import ChaosF.Section7.Proofs.ArrPositiveSum
public import ChaosF.Section7.Proofs.HatPropExtClass

/-! # Trimming conditional pair weights under the probe -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical S6 S7
open scoped ENNReal

def w2_hat_ExtTest {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (Y : Fin N → Fin N → ℝ → Pos)
    (J O : Finset (Fin N)) (κ C : ℝ) (g : (Fin 2 → Phase) → ℝ) (M : ℝ) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ S : Finset (Fin 2 → Fin N),
    (∀ e ∈ S, ∀ i, e i ∉ O ∧ e i ∉ J) →
    (∀ e ∈ S, Function.Injective e ∧ Fine F L b Z Y κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
      arr_rep_speed F L b (n:=0) (4*logScale N^2) (fun j => Z (e j)) ∧
      g (fun j => Z (e j)) ≤ (N:ℝ)^6) →
    ∀ D : ℕ, (∀ i, (S.filter fun e => ∃ j, e j = i).card ≤ D) →
      ∑ e ∈ S, g (fun j => Z (e j)) ≤
        S.card*((N:ℝ)^10)⁻¹ + C*(z/scRf N)^2*M*D

theorem w2_hat_ext_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      ∀ (J : Finset (Fin N)) (g : Config N → (Fin 2 → Phase) → ℝ) (M : ℝ), arr_ExtPrice F L false J g M →
        F.OffGood N L.I.a a fun Zh ξ =>
          let Z := shift Zh ξ
          let Y := arr_hat_y F L χ Zh Z
          ∃ O : Finset (Fin N), (O.card:ℝ) ≤ A*logScale N^m*likelihoodScale N ∧
            w2_hat_ExtTest F L false Z Y J O κ (A*logScale N^m) (g Z) M := by
  obtain ⟨C,hC,m,N₁,hclass⟩ := w2_hat_ext_class P hP Bs T pad Cf cf κ χ hχ hκ 0 a ha 6 64 1
  obtain ⟨N₃,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  obtain ⟨N₄,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₅,hscale⟩ := arr_probe_scales Cf 1 one_pos Bs
  refine ⟨512*C,by positivity,m+1,N₁+N₃+N₄+N₅+3,?_⟩
  intro F N L hN h ho J g M hm
  obtain ⟨Λ,hout⟩ := ho
  have hok := hout.1
  let b := false
  obtain ⟨R,hR,hR',hr,hcover⟩ := arr_positive_grid (N:=N) (by omega)
  have hlog := tcl_log_ge_one N (by omega)
  let l := logScale N
  have hl : 1 ≤ l := st_logScale_one h.two
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hu : Real.log N ≤ l := Real.log_le_log hn (by linarith : (N:ℝ) ≤ 2*N)
  have hM := hm.1
  have hw := hwin N (by omega) F _ h
  have hp : scTau N < pad := by linarith [(hpad F N _ (by omega) h).1,h.env.data.pad_pos]
  have hs := arr_rep_setup (b:=false) hw hok hp
  obtain ⟨hexp,_,_,_,_,hrf⟩ := hscale N (by omega) h.two
  have hQ := arr_rep_speed_meas (n:=0) hs (8*logScale N^2)

  let Q (r : ℝ) (X : Config N) (w : Fin 2 → Phase) :=
    arr_rep_speed F L b (n:=0) (4*logScale N^2) w ∧ r ≤ g X w
  let Q' (r : ℝ) (X : Config N) (w : Fin 2 → Phase) :=
    arr_rep_speed F L b (n:=0) (8*logScale N^2) w ∧ ENNReal.ofReal r ≤ ENNReal.ofReal (g X w)
  let ι := ↥R
  have H := hclass F N L (by omega) h ⟨Λ,hout⟩
    ι (by simpa [ι] using hR') (by simpa [ι] using hR) J
    (fun e => Q e.1) (fun e => Q' e.1) (fun e => M/e.1) (by
    intro e
    have hpr := hr _ e.2
    refine ⟨(hQ.preimage measurable_snd).inter
        (measurableSet_le measurable_const hm.2.1.ennreal_ofReal), ?_, ?_, div_nonneg hM hpr.le,
        arr_ext_mark hm _ hpr⟩
    · intro X Y he
      unfold Q'
      rw [hm.2.2.1 X Y he]
    intro X w ξ hξ hw
    refine ⟨?_,?_⟩
    · have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have hB : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
      have hU : scBf N/4 ≤ 2*logScale N^2 := by nlinarith [st_logScale_one h.two]
      have hshift := arr_visit_speed_shift P Bs T pad Cf cf _ h hexp hrf
        (2*logScale N^2) hU w ξ hξ (hw.1.trans_eq (by ring))
      exact hshift.trans_eq (by ring)
    · rw [hm.2.2.2.1]
      exact ENNReal.ofReal_le_ofReal hw.2)
  refine arr_hat_mono H ?_
  intro Zh ξ
  dsimp only
  rintro ⟨O,hO,hO'⟩
  let Z := shift Zh ξ
  let Y := arr_hat_y F L χ Zh Z
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hle : Real.log N ≤ l^(m+1) :=
    hu.trans (by rw [pow_succ]; exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hl))
  refine ⟨O,hO.trans ?_,?_⟩
  · have hu' : (Real.log N)^m ≤ l^(m+1) :=
      (pow_le_pow_left₀ (by linarith) hu _).trans (pow_le_pow_right₀ hl (by omega))
    change _ ≤ 512*C*l^(m+1)*_
    have hle' : C ≤ 512*C := by linarith
    gcongr
  intro z hz S havoid hf d hdeg
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hz₀ := hε.trans_le hz.1
  obtain ⟨z',hz',hz₁,hz₂⟩ := tut_shell F.E N hε z hz
  let w (e : Fin 2 → Fin N) := g Z fun j => Z (e j)
  let K := C*((z'/scRf N)^2*M)*d
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine (arr_positive_sum S R w _ K (by positivity : 0 ≤ ((N:ℝ)^10)⁻¹) hK
    (fun _ he => (hr _ he).le) (fun e he hw => hcover _ ⟨hw,(hf e he).2.2.2⟩) ?_).trans ?_
  · intro x hx
    let R' := S.filter fun e => x ≤ w e
    have hsub : R' ⊆ S := Finset.filter_subset _ _

    have hcount := hO' ⟨x,hx⟩ z' hz' R' (fun e he i => (havoid e (hsub he) i).1)
      (by
        intro e he
        obtain ⟨hi,hfine,hspeed,_⟩ := hf e (hsub he)
        exact ⟨hi,(tut_shell_fine F N L b Z κ (by linarith) Y z z' hz₀ _ hz₁ hz₂ _ _).1 hfine,
          (fun i => (havoid e (hsub he) i).2),hspeed,(Finset.mem_filter.mp he).2⟩) d
      (fun v => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hdeg v))
    have hx' := hr x hx
    refine (mul_le_mul_of_nonneg_left hcount hx'.le).trans_eq ?_
    change x*(C*((z'/scRf N)^2*(M/x))*d) = C*((z'/scRf N)^2*M)*d
    field_simp [hx'.ne']
  apply add_le_add le_rfl
  have hr₀ : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hz'₀ := hz₀.le.trans hz₁
  have hR₀ := hR.trans (mul_le_mul_of_nonneg_left hle (by norm_num))
  change 2*R.card*(C*((z'/scRf N)^2*M)*d) ≤ 512*C*l^(m+1)*(z/scRf N)^2*M*d
  calc
    _ ≤ 2*(64*l^(m+1))*(C*((2*z/scRf N)^2*M)*d) := by gcongr
    _ = 512*C*l^(m+1)*(z/scRf N)^2*M*d := by ring
    _ ≤ _ := by rfl

end ChaosF.Proofs
