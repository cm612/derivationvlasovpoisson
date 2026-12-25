module

public import ChaosF.Section7.Proofs.PdoD
public import ChaosF.Section7.Proofs.PdoE
public import ChaosF.Section7.Proofs.OutAllowance
public import ChaosF.Section3.Proofs.WsAll
public import ChaosF.Section6.Proofs.CurrentOffGoodAnd
public import ChaosF.Section6.Proofs.CurrentOffGoodProduct

/-! # The outer path data from the lists, the tests at both ends, the signed sum and the annulus -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7 Set MeasureTheory

set_option maxHeartbeats 800000 in
theorem pdo_path_data_outer (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hP : P.Ok)
    (a₀ : ℝ) (ha₀ : 0 < a₀) (r : RunConst) (hr : r.Pos) (A : ℝ)
    (hlong : ∀ a : ℝ, 0 < a → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ jo < nSteps (outerLen T N) te,
        ∃ J S₁ S₀ : Finset (Fin N), Inherited E Z (outStep R E Z te J jo) (outU R E Z te jo) c (C * logScale N ^ m) ∧ LongLists (outStep R E Z te J jo) E χ Z c (C * logScale N ^ m) m₁ S₁ S₀)
    (hhat : ∀ κ a : ℝ, 1 ≤ κ → 0 < a → ∀ (Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ),
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) →
        F.OffGood N L.I.a a fun Zh ξ => let Z := shift Zh ξ; let y := fun i j t => ypos F L false Z i j t + if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
          ∀ S₀ : Finset (Fin N), L.I.Prices F.E false (Cl * logScale N ^ ml) S₀ Z → (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l)) ≤ Cl * logScale N ^ ml) → RList F L false Z (Cl * logScale N ^ ml) S₀ →
            ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ S ⊆ S₀ \ O,
              ArrTests F L χ false Z y κ (Ct * logScale N ^ mt) (C * logScale N ^ m) c S₀ S ∧ OutTests F L χ false Z y κ (Ct * logScale N ^ mt) c S₀ S)
    (harr : ∀ κ a : ℝ, 1 ≤ κ → 0 < a →
      OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S => ArrTests F L χ back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S)
    (hout : ∀ κ a : ℝ, 1 ≤ κ → 0 < a →
      OnArray P Bs T pad Cf cf a fun F L back Z Λ _ c S₀ S => L.Outer → RList F L back Z Λ S₀ → OutTests F L χ back Z (ypos F L back Z) κ Λ c S₀ S)
    (hsign : ∀ (Cl : ℝ) (ml : ℕ), ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) →
      F.OffGood N L.I.a a fun Zh ξ => ∃ S : Finset (Fin N), (Sᶜ.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ S ⊆ F.canon L.I.a (shift Zh ξ) A m₁ ∧
        |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), incr F L χ Zh (shift Zh ξ) i j| ≤ tiny L c ∧
        ∀ i ∈ S, ∑ j ∈ S.erase i, |incr F L χ Zh (shift Zh ξ) i j| ≤ C * logScale N ^ m * sStar2 F.E N)
    (hann : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∀ D : Finset (Fin N),
        ((Dᶜ.filter fun i => ∃ k ∈ D, ∃ u ∈ Icc I.a I.b, ‖(I.path E back u (Z i)).1 - (I.path E back u (Z k)).1‖ < dPlus I.h N).card : ℝ) ≤ C * logScale N ^ m * (likelihoodScale N + ∑ k ∈ D, (1 + ‖(Z k).2‖))) :
    ∃ mA : ℕ, ∀ mc ≥ mA, ∃ c₀ Cl : ℝ, 0 < c₀ ∧ ∃ ml m₁ : ℕ, ∀ κ ≥ (1 : ℝ), ∀ (Ct : ℝ) (mt : ℕ), ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∃ m₂ k N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt KR : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → IsTrunc Bs (scRf N) KR → Tested (N := N) E a₀ k fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ jo < nSteps (outerLen T N) te, ∃ J : Finset (Fin N),
        let F := (pdo_re P R E Kt KR Z te J jo).1; let L := (pdo_re P R E Kt KR Z te J jo).2
        (∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N) ∧ L.Outer ∧ ∃ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) ∧ Z L.I.a = shift Zh ξ ∧ let U := Uhat F L χ Zh (Z L.I.a)
          (∃ S₀ S : Finset (Fin N), PathData F L Z U χ κ c₀ c₁ (Cl * logScale N ^ ml) (Ct * logScale N ^ mt) (C₁ * logScale N ^ m₂) m₁ S₀ S) ∧
          ∃ S : Finset (Fin N), (Sᶜ.card : ℝ) ≤ C₁ * logScale N ^ m₂ * likelihoodScale N ∧ S ⊆ F.canon L.I.a (Z L.I.a) A mc ∧
            |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), incr F L χ Zh (Z L.I.a) i j| ≤ tiny L c₁ ∧
            ∀ i ∈ S, ∑ j ∈ S.erase i, |incr F L χ Zh (Z L.I.a) i j| ≤ C₁ * logScale N ^ m₂ * sStar2 E N := by
  obtain ⟨cs, Cs, hcs, hCs, ms, m₁, mts, Ns, hL⟩ := hlong (a₀ + 2) (by linarith)
  obtain ⟨Cu, hCu, mu', mtu, Nu, hU⟩ := out_long_allowance_of ws_signed_all T pad Cf cf (a₀ + 2) (by linarith) r hr
  obtain ⟨Cn, hCn, mn, Nn, hAn⟩ := hann (a₀ + 5) (by linarith)
  let Cl := Cs + Cu + 1
  let ml := max ms mu'
  have hCl : 1 ≤ Cl := by simp only [Cl]; linarith
  have hCl0 : 0 ≤ Cl := zero_le_one.trans hCl
  obtain ⟨mA, hSg⟩ := hsign Cl ml
  refine ⟨mA, fun mc hmc => ?_⟩
  obtain ⟨Cg, cg, hCg, hcg, mg, Ng, hSgn⟩ := hSg mc hmc (a₀ + 6) (by linarith)
  refine ⟨cs, Cl, hcs, ml, m₁, ?_⟩
  intro κ hκ Ct mt
  obtain ⟨Ch, ch, hCh, hch, mh, Nh, hHat⟩ := hhat κ (a₀ + 6) hκ (by linarith) Cl ml Ct mt
  obtain ⟨Ca, ca, hCa, hca, ma, Na, hArr⟩ := harr κ (a₀ + 5) hκ (by linarith) Cl ml Ct mt
  let Ct' := max Ct Cl
  let mt' := max mt ml
  obtain ⟨Co, co, hCo, hco, mo, No, hOut⟩ := hout κ (a₀ + 5) hκ (by linarith) Cl ml Ct' mt'
  let c₁ := min (min ch ca) (min co (min cg (1 / 100)))
  have hc₁ : 0 < c₁ := lt_min (lt_min hch hca) (lt_min hco (lt_min hcg (by norm_num)))
  have hc₁h : c₁ ≤ ch := (min_le_left _ _).trans (min_le_left _ _)
  have hc₁a : c₁ ≤ ca := (min_le_left _ _).trans (min_le_right _ _)
  have hc₁o : c₁ ≤ co := (min_le_right _ _).trans (min_le_left _ _)
  have hc₁g : c₁ ≤ cg := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc₁v : c₁ ≤ 1 / 100 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let X := Cl + Ch + Ca + Co + 2 * Cn * (1 + Cl)
  let C₁ := Cl + Ca + Ch + Cg + 5 * X
  let m₂ := ml + ma + mn + mh + mo + mg + 2
  refine ⟨c₁, C₁, hc₁, m₂, max (max mts mtu + 1) 16 + 1, ?_⟩
  by_cases hT : 0 < T; swap
  · exact ⟨0, fun E hE hET => absurd (hET ▸ hE.data.T_pos) hT⟩
  obtain ⟨Np, hpart⟩ := partition_lengths_proof T hT
  obtain ⟨Nf, hfam⟩ := tested_of_family_proof (a₀ + 1) 16
  obtain ⟨Nv, hvary⟩ := pdo_vary P Bs T pad Cf cf χ c₁ hc₁v
  obtain ⟨Nq, hprod⟩ := current_offgood_product P hP Bs T pad Cf cf
  refine ⟨max (max (max (max Ns Nu) (max Nn Ng)) (max (max Nh Na) (max No Nv))) (max (max Np Nf) (max (max ⌈T⌉₊ 3) Nq)), ?_⟩
  intro E hE hET N hN hN2 Kt KR hKt hKR
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨⟨hNs, hNu⟩, hNn, hNg⟩, ⟨hNh, hNa⟩, hNo, hNv⟩, ⟨hNp, hNf⟩, ⟨hNT, hN3⟩, hNq⟩ := hN
  have hTN : T ≤ N := (Nat.le_ceil T).trans (by exact_mod_cast hNT)
  obtain ⟨_, hnI, hnA, _, hOm, hIm, hAm, _, hOeq⟩ := hpart N hNp
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hH : 0 < sch1 N := by unfold sch1 powScale; positivity
  have hl0 : 0 < innerLen T N := lt_of_lt_of_le (by
    have : 0 < scH N := powScale_pos _ (by omega)
    linarith) hIm.1
  have hp1 : 1 ≤ likelihoodScale N := pdt_p_one hN2
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans hp1
  have hlog : 1 ≤ logScale N := pdt_logScale_one hN2
  have hlog0 : 0 ≤ logScale N := zero_le_one.trans hlog
  have hd0 : 0 ≤ scd1 N := by unfold scd1 powScale; positivity
  have hmono (C : ℝ) (m m' : ℕ) (hC : 0 ≤ C) (hm : m ≤ m') (C' : ℝ) (hCC : C ≤ C') :
      C * logScale N ^ m ≤ C' * logScale N ^ m' :=
    mul_le_mul hCC (pow_le_pow_right₀ hlog hm) (pow_nonneg hlog0 _) (hC.trans hCC)
  have hCt' : Cl * logScale N ^ ml ≤ Ct' * logScale N ^ mt' :=
    hmono Cl ml mt' hCl0 (le_max_right _ _) Ct' (le_max_right _ _)
  have hCt : Ct * logScale N ^ mt ≤ Ct' * logScale N ^ mt' := by
    rcases le_total Ct 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hlog0 _)).trans
        (mul_nonneg (hCl0.trans (le_max_right _ _)) (pow_nonneg hlog0 _))
    · exact hmono Ct mt mt' h (le_max_left _ _) Ct' (le_max_left _ _)
  have htimes (te : ℝ) (hte : te ∈ obsMesh E.T N) (jo : ℕ) (hj : jo < nSteps (outerLen T N) te) :
      let α := startOf (avgLen T N) (jo / nAvg T N)
      let θ := endOf (avgLen T N) te (jo / nAvg T N)
      let a := startOf (outerLen T N) jo
      let b := endOf (outerLen T N) te jo
      jo < nSteps (innerLen T N) te ∧ 0 ≤ α ∧ α ≤ a ∧ a ≤ b ∧ b ≤ θ ∧ θ ≤ T ∧ b - a ≤ sch1 N ∧ θ - α ≤ scTau N := by
    have hte' : 0 ≤ te ∧ te ≤ T := by
      obtain ⟨n, hn⟩ := hte
      rw [hn, hET]
      exact ⟨le_min hT.le (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le _)), min_le_left _ _⟩
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ :=
      pdo_times (T := T) (te := te) (N := N) (jo := jo) hN2 hnI hnA hl0 hIm.2 hOm.2 hAm.2 hOeq hte'.1 hj
    exact ⟨h0, h1, h2, h3, h4, h5.trans hte'.2, h6, h7⟩
  have hsetup (te : ℝ) (hte : te ∈ obsMesh E.T N) (jo : ℕ) (hj : jo < nSteps (outerLen T N) te)
      (s : ℝ) (hs : s ∈ Icc (startOf (outerLen T N) jo) (endOf (outerLen T N) te jo)) :
      (pdo_F P E Kt KR N te jo).Setup s P Bs T pad Cf cf N :=
    pdo_setup Bs hE hET hN2 hKt hKR (htimes te hte jo hj) s hs
  have hok (te : ℝ) (hte : te ∈ obsMesh E.T N) (jo : ℕ) (hj : jo < nSteps (outerLen T N) te)
      (J : Finset (Fin N)) (Pa : ℝ) (hPa : likelihoodScale N ≤ Pa ∧ Pa ≤ Cl * logScale N ^ ml * pPlus (sch1 N) N) :=
    pdo_ok (Kt := Kt) (KR := KR) hP hET hN2 (htimes te hte jo hj) J Pa hPa
  have hOR (te : ℝ) (hte : te ∈ obsMesh E.T N) (jo : ℕ) (hj : jo < nSteps (outerLen T N) te) :
      OutRestart P (pdo_F P E Kt KR N te jo) (pdo_L P E N te jo) (Cl * logScale N ^ ml) := by
    have hge := pdt_pPlus_ge (sch1 N) N hH.le
    refine ⟨hok te hte jo hj ∅ _ ⟨le_rfl, hge.trans (le_mul_of_one_le_left (hp0.trans hge)
      (one_le_mul_of_one_le_of_one_le hCl (one_le_pow₀ hlog)))⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  have hstart (te : ℝ) (hte : te ∈ obsMesh E.T N) (jo : ℕ) (hj : jo < nSteps (outerLen T N) te) (back : Bool) :
      (pdo_L P E N te jo).I.from' back ∈ Icc (startOf (outerLen T N) jo) (endOf (outerLen T N) te jo) := by
    have h3 := (htimes te hte jo hj).2.2.2.1
    cases back <;> simp [pdo_L, Step.from', hET, h3]
  have hInTime (te : ℝ) (hte : te ∈ obsMesh E.T N) (jo : ℕ) (hj : jo < nSteps (outerLen T N) te) :
      (pdo_L P E N te jo).I.InTime T := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := htimes te hte jo hj
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pdo_L, hET]
    · exact h1.trans h2
    · exact h3
    · exact h4.trans h5
    · exact h6
  let k := fdiffInnerGrid T N
  let te' : k → ℝ := fun x => x.1.1.1
  let j' : k → ℕ := fun x => x.1.1.2
  let good : k → Prop := fun x => te' x ∈ obsMesh E.T N ∧ j' x < nSteps (outerLen T N) (te' x)
  let Fx : k → Pred := fun x => pdo_F P E Kt KR N (te' x) (j' x)
  let Lx : k → Restart N := fun x => pdo_L P E N (te' x) (j' x)
  let st : k → ℝ := fun x => (Lx x).I.from' x.1.2
  let Qf : (x : k) → Config N → Prop := fun x Z => ∃ ξ : Fin N → Pos, (∀ i, ‖ξ i‖ ≤ 1) ∧
    pdo_HatQ (Fx x) (Lx x) χ κ (Cl * logScale N ^ ml) (Ct * logScale N ^ mt) (Ch * logScale N ^ mh) ch
      (Ch * logScale N ^ mh * likelihoodScale N) (currentOffsetUp (scRf N) Z ξ) ξ ∧
    pdo_SgnQ (Fx x) (Lx x) χ A mc (Cg * logScale N ^ mg * likelihoodScale N) cg (Cg * logScale N ^ mg * sStar2 (Fx x).E N)
      (currentOffsetUp (scRf N) Z ξ) ξ
  let Qt : (x : k) → Config N → Prop := fun x Z =>
    ∀ S₀ : Finset (Fin N), (Lx x).I.Prices E true (Cl * logScale N ^ ml) S₀ Z →
      (∀ i, ∑ l ∈ S₀.erase i, min 1 ((Lx x).I.Bker E true (scd1 N) (Z i) (Z l)) ≤ Cl * logScale N ^ ml) →
        (∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * logScale N ^ ma * likelihoodScale N ∧ ∀ S ⊆ S₀ \ O,
          ArrTests (Fx x) (Lx x) χ true Z (ypos (Fx x) (Lx x) true Z) κ (Ct * logScale N ^ mt) (Ca * logScale N ^ ma) ca S₀ S) ∧
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Co * logScale N ^ mo * likelihoodScale N ∧ ∀ S ⊆ S₀ \ O,
          (Lx x).Outer → RList (Fx x) (Lx x) true Z (Ct' * logScale N ^ mt') S₀ →
            OutTests (Fx x) (Lx x) χ true Z (ypos (Fx x) (Lx x) true Z) κ (Ct' * logScale N ^ mt') co S₀ S
  let Qa : (x : k) → Config N → Prop := fun x Z =>
    ∀ D : Finset (Fin N), ((Dᶜ.filter fun i => ∃ k ∈ D, ∃ u ∈ Icc (Lx x).I.a (Lx x).I.b,
      ‖((Lx x).I.path E x.1.2 u (Z i)).1 - ((Lx x).I.path E x.1.2 u (Z k)).1‖ < dPlus (sch1 N) N).card : ℝ) ≤
        Cn * logScale N ^ mn * (likelihoodScale N + ∑ k ∈ D, (1 + ‖(Z k).2‖))
  let Q : (x : k) → Config N → Prop := fun x Z => (x.1.2 = false → Qf x Z) ∧ (x.1.2 = true → Qt x Z) ∧ Qa x Z
  have hex : ∀ x : k, ∃ G : Set (Config N), ∃ s' : ℝ, s' ∈ Icc 0 E.T ∧ SampleGood (a₀ + 2) 1 (productLaw E.f s' N) G ∧
      (good x → s' = st x ∧ ∀ Z ∈ G, Q x Z) := by
    intro x
    by_cases hg : good x
    · obtain ⟨hte, hj⟩ := hg
      have hs := hstart _ hte _ hj x.1.2
      have hSet := hsetup _ hte _ hj _ hs
      have hsI : st x ∈ Icc 0 E.T := ⟨hSet.ok.start.trans hSet.mem.1, hSet.mem.2.trans hSet.ok.stop⟩
      have hsc : (Lx x).I.Scales := Or.inr (Or.inl ⟨rfl, rfl⟩)
      obtain ⟨G₂, hG₂, h₂⟩ := hAn E hE hET N hNn hN2 _ hsc (hInTime _ hte _ hj) x.1.2
      have hfin : ∃ G₁ : Set (Config N), ∃ C : ℝ, 0 ≤ C ∧ C ≤ 7 ∧ SampleGood (a₀ + 5) C (productLaw E.f (st x) N) G₁ ∧
          ∀ Z ∈ G₁, (x.1.2 = false → Qf x Z) ∧ (x.1.2 = true → Qt x Z) := by
        cases hb : x.1.2
        · have hSa : (Fx x).Setup (Lx x).I.a P Bs T pad Cf cf N := by
            have := hSet
            rw [hb] at this
            exact this
          have h1 := hHat (Fx x) N (Lx x) hNh hSa (hOR _ hte _ hj)
          have h2 := hSgn (Fx x) N (Lx x) hNg hSa (hOR _ hte _ hj)
          have h12 := current_offgood_and (a := a₀ + 5) hp1
            (show (Fx x).OffGood N (Lx x).I.a (a₀ + 5 + 1)
              (pdo_HatQ (Fx x) (Lx x) χ κ (Cl * logScale N ^ ml) (Ct * logScale N ^ mt) (Ch * logScale N ^ mh) ch
                (Ch * logScale N ^ mh * likelihoodScale N)) by
              rw [show a₀ + 5 + 1 = a₀ + 6 by ring]; exact h1)
            (show (Fx x).OffGood N (Lx x).I.a (a₀ + 5 + 1)
              (pdo_SgnQ (Fx x) (Lx x) χ A mc (Cg * logScale N ^ mg * likelihoodScale N) cg
                (Cg * logScale N ^ mg * sStar2 (Fx x).E N)) by
              rw [show a₀ + 5 + 1 = a₀ + 6 by ring]; exact h2)
          obtain ⟨ξ, hξ, H, hH4, hHQ⟩ := hprod (Fx x) N (Lx x).I.a hNq hSa _ _ h12
          have hst : st x = (Lx x).I.a := by simp only [st, hb]; rfl
          refine ⟨H, 4, by norm_num, by norm_num, hst ▸ hH4, fun Z hZ => ⟨fun _ => ⟨ξ, hξ, hHQ Z hZ⟩, fun h => absurd h (by simp)⟩⟩
        · have hSet' : (Fx x).Setup ((Lx x).I.from' true) P Bs T pad Cf cf N := by
            have := hSet
            rw [hb] at this
            exact this
          obtain ⟨Ga, hGa, ha⟩ := hArr (Fx x) N (Lx x) true hNa hSet' (hOR _ hte _ hj).1
          obtain ⟨Go, hGo, ho⟩ := hOut (Fx x) N (Lx x) true hNo hSet' (hOR _ hte _ hj).1
          have hst : st x = (Lx x).I.from' true := by simp only [st, hb]
          refine ⟨Ga ∩ Go, 1 + 1, by norm_num, by norm_num, hst ▸ pdo_sample_union zero_le_one zero_le_one hGa hGo,
            fun Z hZ => ⟨fun h => absurd h (by simp), fun _ S₀ h1 h2 => ⟨ha Z hZ.1 S₀ h1 h2, ho Z hZ.2 S₀ h1 h2⟩⟩⟩
      obtain ⟨G₁, C, hC0, hC7, hG₁, h₁⟩ := hfin
      refine ⟨G₁ ∩ G₂, st x, hsI, ?_, fun _ => ⟨rfl, fun Z hZ => ⟨(h₁ Z hZ.1).1, (h₁ Z hZ.1).2, h₂ Z hZ.2⟩⟩⟩
      exact pdo_sample_down (pdo_sample_union hC0 zero_le_one hG₁ hG₂) (by linarith) (by linarith) hp1
    · refine ⟨univ, 0, ⟨le_rfl, hE.data.T_pos.le⟩, ⟨MeasurableSet.univ, by simp⟩, fun h => absurd h hg⟩
  choose G s' h1 h2 h3 using hex
  have hcard : (Fintype.card k : ℝ) ≤ (N : ℝ) ^ 16 := by
    rw [Fintype.card_coe]; exact fdiff_inner_grid_card T N hN3 hT hTN hIm.1
  have h2' : ∀ x, SampleGood (a₀ + 1 + 1) 1 (productLaw E.f (s' x) N) (G x) := fun x => by
    rw [show a₀ + 1 + 1 = a₀ + 2 by ring]; exact h2 x
  have hFam : Tested (N := N) E (a₀ + 1) 16 (fun Z te => ∀ jo < nSteps (outerLen T N) te, ∀ back : Bool,
      ∃ x : k, te' x = te ∧ j' x = jo ∧ x.1.2 = back ∧ Q x (Z (st x))) := by
    refine hfam E N hNf hN2 k hcard s' G (fun x => ⟨h1 x, h2' x⟩) _ ?_
    intro te hte Z _ hZ jo hj back
    have hmem := fdiff_inner_grid_mem T hN2 hT hl0 te (hET ▸ hte) jo (htimes te hte jo hj).1 back
    let x : k := ⟨((te, jo), back), hmem⟩
    have hg : good x := ⟨hte, hj⟩
    obtain ⟨e, hb⟩ := h3 x hg
    have hle : st x ≤ te := by
      have hs := (hstart te hte jo hj back).2
      exact hs.trans (min_le_right _ _)
    have := hZ x (e ▸ hle)
    rw [e] at this
    exact ⟨x, rfl, rfl, rfl, hb _ this⟩
  have hBoth := tested_and_proof hN2 (a := a₀ + 1) (a' := a₀ + 2) (by linarith)
    (hL E hE hET N hNs hN2) (hU E hE hET N hNu hN2) hp1
  have hAll := tested_and_proof hN2 (a := a₀) (a' := a₀ + 1) le_rfl hBoth hFam hp1
  refine pdt_tested_mono hAll ?_
  intro te hte Z hsol ⟨⟨hQL, hQU⟩, hQF⟩ R hR jo hj
  obtain ⟨_, hα, hαa, hab, hbθ, hθ, hbh, hθα⟩ := htimes te hte jo hj
  obtain ⟨J, S₁, S₀, _, hLL⟩ := hQL R hR jo hj
  have hj' : jo < nSteps (outerLen E.T N) te := by rw [hET]; exact hj
  obtain ⟨_, hPlo, hPhi⟩ := hQU R hR jo J _ (IsLong.outer hj')
  refine ⟨J, ?_⟩
  intro F L
  have hIa : L.I.a = startOf (outerLen T N) jo := by rw [← hET]; rfl
  have hIb : L.I.b = endOf (outerLen T N) te jo := by rw [← hET]; rfl
  have hPp : likelihoodScale N ≤ L.I.P := by
    refine le_trans (le_mul_of_one_le_right hp0 ?_) hPlo
    change 1 ≤ sch1 N / scH N
    rw [one_le_div (show 0 < scH N by unfold scH powScale; positivity)]
    unfold scH sch1 powScale
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hP0 : 0 ≤ L.I.P := hp0.trans hPp
  have hpP : 0 ≤ pPlus (sch1 N) N := hp0.trans (pdt_pPlus_ge _ _ hH.le)
  have hPub : L.I.P ≤ Cl * logScale N ^ ml * pPlus (sch1 N) N :=
    hPhi.trans (mul_le_mul_of_nonneg_right (hmono Cu mu' ml hCu.le (le_max_right _ _) Cl (by simp only [Cl]; linarith)) hpP)
  have hsetupZ : ∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N := by
    intro back
    rw [show L.I.from' back = (pdo_L P E N te jo).I.from' back by cases back <;> rfl]
    exact hsetup te hte jo hj _ (hstart te hte jo hj back)
  have hokZ : L.Ok F (Cl * logScale N ^ ml) := hok te hte jo hj J L.I.P ⟨hPp, hPub⟩
  have hLOut : L.Outer := ⟨rfl, rfl, rfl, rfl⟩
  have hΛs : Cs * logScale N ^ ms ≤ Cl * logScale N ^ ml :=
    hmono Cs ms ml hCs.le (le_max_left _ _) Cl (by simp only [Cl]; linarith)
  have hlistm : StepList L.I E χ Z cs (Cl * logScale N ^ ml) m₁ S₀ := pdt_list_mono hLL.list hΛs hH.le hP0 hd0
  have hrlist : ∀ back, RList F L back (Z (L.I.from' back)) (Cl * logScale N ^ ml) S₀ := fun back =>
    ⟨hLL.gap rfl back, fun i hi => (hLL.capped_r rfl back i hi).trans hΛs⟩
  -- the two family elements
  have hfs (back : Bool) : L.I.from' back = (pdo_L P E N te jo).I.from' back := by cases back <;> rfl
  have hQx (back : Bool) : (back = false → ∃ ξ : Fin N → Pos, (∀ i, ‖ξ i‖ ≤ 1) ∧
        pdo_HatQ F (pdo_L P E N te jo) χ κ (Cl * logScale N ^ ml) (Ct * logScale N ^ mt) (Ch * logScale N ^ mh) ch
          (Ch * logScale N ^ mh * likelihoodScale N) (currentOffsetUp (scRf N) (Z (L.I.from' back)) ξ) ξ ∧
        pdo_SgnQ F (pdo_L P E N te jo) χ A mc (Cg * logScale N ^ mg * likelihoodScale N) cg (Cg * logScale N ^ mg * sStar2 E N)
          (currentOffsetUp (scRf N) (Z (L.I.from' back)) ξ) ξ) ∧
      (back = true → ∀ S₀ : Finset (Fin N), (pdo_L P E N te jo).I.Prices E true (Cl * logScale N ^ ml) S₀ (Z (L.I.from' back)) →
        (∀ i, ∑ l ∈ S₀.erase i, min 1 ((pdo_L P E N te jo).I.Bker E true (scd1 N) (Z (L.I.from' back) i) (Z (L.I.from' back) l)) ≤ Cl * logScale N ^ ml) →
          (∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * logScale N ^ ma * likelihoodScale N ∧ ∀ S ⊆ S₀ \ O,
            ArrTests F (pdo_L P E N te jo) χ true (Z (L.I.from' back)) (ypos F (pdo_L P E N te jo) true (Z (L.I.from' back))) κ (Ct * logScale N ^ mt) (Ca * logScale N ^ ma) ca S₀ S) ∧
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Co * logScale N ^ mo * likelihoodScale N ∧ ∀ S ⊆ S₀ \ O,
            (pdo_L P E N te jo).Outer → RList F (pdo_L P E N te jo) true (Z (L.I.from' back)) (Ct' * logScale N ^ mt') S₀ →
              OutTests F (pdo_L P E N te jo) χ true (Z (L.I.from' back)) (ypos F (pdo_L P E N te jo) true (Z (L.I.from' back))) κ (Ct' * logScale N ^ mt') co S₀ S) ∧
      ∀ D : Finset (Fin N), ((Dᶜ.filter fun i => ∃ k ∈ D, ∃ u ∈ Icc L.I.a L.I.b,
        ‖(L.I.path E back u (Z (L.I.from' back) i)).1 - (L.I.path E back u (Z (L.I.from' back) k)).1‖ < dPlus (sch1 N) N).card : ℝ) ≤
          Cn * logScale N ^ mn * (likelihoodScale N + ∑ k ∈ D, (1 + ‖(Z (L.I.from' back) k).2‖)) := by
    obtain ⟨x, hxt, hxj, hxb, hq⟩ := hQF jo hj back
    obtain ⟨⟨⟨xte, xj⟩, xb⟩, hxm⟩ := x
    change xte = te at hxt
    change xj = jo at hxj
    change xb = back at hxb
    subst hxt hxj hxb
    have hZst : Z ((pdo_L P E N xte xj).I.from' xb) = Z (L.I.from' xb) := by rw [hfs]
    change (_ ∧ _ ∧ _) at hq
    obtain ⟨hq0, hq1, hq2⟩ := hq
    change xb = false → Qf _ (Z ((pdo_L P E N xte xj).I.from' xb)) at hq0
    change xb = true → Qt _ (Z ((pdo_L P E N xte xj).I.from' xb)) at hq1
    change Qa _ (Z ((pdo_L P E N xte xj).I.from' xb)) at hq2
    rw [hZst] at hq0 hq1 hq2
    have hha : (pdo_L P E N xte xj).I.a = L.I.a := by rw [hIa, ← hET]; rfl
    have hhb : (pdo_L P E N xte xj).I.b = L.I.b := by rw [hIb, ← hET]; rfl
    refine ⟨hq0, hq1, fun D => ?_⟩
    have h := hq2 D
    change ((Dᶜ.filter fun i => ∃ k ∈ D, ∃ u ∈ Icc (pdo_L P E N xte xj).I.a (pdo_L P E N xte xj).I.b,
      ‖((pdo_L P E N xte xj).I.path E xb u (Z (L.I.from' xb) i)).1 - ((pdo_L P E N xte xj).I.path E xb u (Z (L.I.from' xb) k)).1‖ < dPlus (sch1 N) N).card : ℝ) ≤ _ at h
    have hpath (u : ℝ) (z : Phase) : (pdo_L P E N xte xj).I.path E xb u z = L.I.path E xb u z :=
      pdt_path_congr hha hhb xb u z
    simpa only [hpath, hha, hhb] using h
  -- the end `a`: coarse marks, offsets, the translated visits and the signed sum
  obtain ⟨ξ, hξ, hHQ, hSQ⟩ := (hQx false).1 rfl
  set Zh := currentOffsetUp (scRf N) (Z (L.I.from' false)) ξ with hZh
  have hsh : shift Zh ξ = Z L.I.a := current_offset_down_up (scRf N) (Z (L.I.from' false)) ξ
  have hha : L.I.a = (pdo_L P E N te jo).I.a := rfl
  have hHQ' := hHQ
  unfold pdo_HatQ at hHQ'
  simp only [hsh] at hHQ'
  have hpr : (pdo_L P E N te jo).I.Prices E false (Cl * logScale N ^ ml) S₀ (Z L.I.a) :=
    pdt_prices_congr (I := L.I) (I' := (pdo_L P E N te jo).I) rfl rfl rfl rfl false (hlistm.prices false)
  have hcap : ∀ i, ∑ l ∈ S₀.erase i, min 1 ((pdo_L P E N te jo).I.Bker E false (scd1 N) (Z L.I.a i) (Z L.I.a l)) ≤ Cl * logScale N ^ ml := by
    intro i
    refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => ?_) (hlistm.capped false i)
    rw [pdt_Bker_congr (N := N) (E := E) (I := (pdo_L P E N te jo).I) (I' := L.I) rfl rfl rfl]
    rfl
  obtain ⟨Of, hOfc, hOf⟩ := hHQ' S₀ hpr hcap
    (pdo_rlist_congr (F := F) (L := L) (L' := pdo_L P E N te jo) rfl rfl rfl (hrlist false))
  obtain ⟨Sg, hSgc, hSgcan, hSgs, hSgr⟩ := hSQ
  rw [hsh] at hSgcan hSgs hSgr
  -- the end `b`
  have hpr1 : (pdo_L P E N te jo).I.Prices E true (Cl * logScale N ^ ml) S₀ (Z (L.I.from' true)) :=
    pdt_prices_congr (I := L.I) (I' := (pdo_L P E N te jo).I) rfl rfl rfl rfl true (hlistm.prices true)
  have hcap1 : ∀ i, ∑ l ∈ S₀.erase i, min 1 ((pdo_L P E N te jo).I.Bker E true (scd1 N) (Z (L.I.from' true) i) (Z (L.I.from' true) l)) ≤ Cl * logScale N ^ ml := by
    intro i
    refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => ?_) (hlistm.capped true i)
    rw [pdt_Bker_congr (N := N) (E := E) (I := (pdo_L P E N te jo).I) (I' := L.I) rfl rfl rfl]
    rfl
  obtain ⟨⟨Oa, hOac, hOa⟩, Oo, hOoc, hOo⟩ := (hQx true).2.1 rfl S₀ hpr1 hcap1
  have hrl1 : RList F (pdo_L P E N te jo) true (Z (L.I.from' true)) (Ct' * logScale N ^ mt') S₀ := by
    have h := pdo_rlist_congr (F := F) (L := L) (L' := pdo_L P E N te jo) rfl rfl rfl (hrlist true)
    exact ⟨h.gap, fun i hi => (h.capped i hi).trans hCt'⟩
  have hcontact := hlistm.contact
  have hBex (back : Bool) : ∃ B : Finset (Fin N),
      (B.card : ℝ) ≤ Cn * logScale N ^ mn * (likelihoodScale N + ∑ k ∈ S₀ᶜ, (1 + ‖(Z (L.I.from' back) k).2‖)) ∧
      ∀ i ∈ S₀, i ∉ B → ∀ k, k ∉ S₀ → ∀ u ∈ Icc L.I.a L.I.b,
        dPlus L.I.h N ≤ ‖(L.I.ref E Z back u i).1 - (L.I.ref E Z back u k).1‖ := by
    have hB := (hQx back).2.2 S₀ᶜ
    rw [compl_compl] at hB
    refine ⟨_, hB, fun i hi hiB k hk u hu => ?_⟩
    have hn : ¬ ∃ k ∈ S₀ᶜ, ∃ u ∈ Icc L.I.a L.I.b,
        ‖(L.I.path E back u (Z (L.I.from' back) i)).1 - (L.I.path E back u (Z (L.I.from' back) k)).1‖ < dPlus (sch1 N) N :=
      fun h => hiB (Finset.mem_filter.mpr ⟨hi, h⟩)
    simp only [not_exists, not_and, not_lt] at hn
    exact hn k (Finset.mem_compl.mpr hk) u hu
  choose B hBc hBa using hBex
  let D := Of ∪ Oa ∪ Oo ∪ B false ∪ B true
  let S := S₀ \ D
  have hDsub : ∀ O : Finset (Fin N), O ⊆ D → S ⊆ S₀ \ O := fun O hO i hi => by
    have h := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨h.1, fun hm => h.2 (hO hm)⟩
  have hSf : S ⊆ S₀ \ Of := hDsub _ fun i hi => by simp only [D, Finset.mem_union]; tauto
  have hSa : S ⊆ S₀ \ Oa := hDsub _ fun i hi => by simp only [D, Finset.mem_union]; tauto
  have hSo : S ⊆ S₀ \ Oo := hDsub _ fun i hi => by simp only [D, Finset.mem_union]; tauto
  set Pa := L.I.P with hPa_def
  have hPa0 : 0 ≤ Pa := hP0
  have hS₀c : ((S₀ᶜ).card : ℝ) ≤ Cl * logScale N ^ ml * Pa := hcontact.list.missing
  have hsumD (back : Bool) := pdo_sumD (back := back) hcontact
  have hab' : L.I.a ≤ L.I.b := by rw [hIa, hIb]; exact hab
  have hpPa : likelihoodScale N ≤ Pa := hPp
  have hBb (back : Bool) : ((B back).card : ℝ) ≤ Cn * (1 + Cl) * logScale N ^ (mn + ml) * Pa := by
    refine (hBc back).trans ?_
    have hint0 (k : Fin N) : 0 ≤ L.I.h⁻¹ * ∫ u in L.I.a..L.I.b, ‖(Z u k).2‖ :=
      mul_nonneg (inv_nonneg.mpr hH.le) (intervalIntegral.integral_nonneg hab' fun _ _ => norm_nonneg _)
    have h1' : ∑ k ∈ S₀ᶜ, (1 + ‖(Z (L.I.from' back) k).2‖) ≤ Cl * logScale N ^ ml * Pa :=
      (Finset.sum_le_sum fun k _ => le_add_of_nonneg_right (hint0 k)).trans (hsumD back)
    have h2'' : likelihoodScale N + ∑ k ∈ S₀ᶜ, (1 + ‖(Z (L.I.from' back) k).2‖) ≤ (1 + Cl) * logScale N ^ ml * Pa := by
      have h3' : Pa ≤ logScale N ^ ml * Pa := le_mul_of_one_le_left hPa0 (one_le_pow₀ hlog)
      linear_combination h1' + hpPa + h3'
    refine (mul_le_mul_of_nonneg_left h2'' (mul_nonneg hCn.le (pow_nonneg hlog0 _))).trans_eq ?_
    rw [pow_add]; ring
  have hObnd (O : Finset (Fin N)) (C : ℝ) (m : ℕ) (hC : 0 ≤ C) (hm : m ≤ ml + ma + mn + mh + mo)
      (h : (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N) :
      (O.card : ℝ) ≤ C * logScale N ^ (ml + ma + mn + mh + mo) * Pa :=
    h.trans (mul_le_mul (hmono C m _ hC hm C le_rfl) hpPa hp0 (mul_nonneg hC (pow_nonneg hlog0 _)))
  have hC' : 0 ≤ Cn * (1 + Cl) := mul_nonneg hCn.le (by linarith)
  have hDc : (D.card : ℝ) ≤ (Ch + Ca + Co + 2 * Cn * (1 + Cl)) * logScale N ^ (ml + ma + mn + mh + mo) * Pa := by
    have h1' : D.card ≤ Of.card + Oa.card + Oo.card + (B false).card + (B true).card := by
      simp only [D]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _)
    have h2'' : (D.card : ℝ) ≤ Of.card + Oa.card + Oo.card + (B false).card + (B true).card := by
      exact_mod_cast h1'
    have m2 : Cn * (1 + Cl) * logScale N ^ (mn + ml) * Pa ≤ Cn * (1 + Cl) * logScale N ^ (ml + ma + mn + mh + mo) * Pa :=
      mul_le_mul_of_nonneg_right (hmono _ _ _ hC' (by omega) _ le_rfl) hPa0
    linear_combination h2'' + hObnd Of Ch mh hCh.le (by omega) hOfc + hObnd Oa Ca ma hCa.le (by omega) hOac +
      hObnd Oo Co mo hCo.le (by omega) hOoc + hBb false + hBb true + 2 * m2
  have hY : 0 ≤ Ch + Ca + Co + 2 * Cn * (1 + Cl) := by linarith
  obtain ⟨hmissing, homit⟩ := pdo_lists (C₁ := C₁) (m₂ := m₂) hcontact hH hab'
    (show L.I.b - L.I.a ≤ L.I.h by rw [hIa, hIb]; exact hbh) hlog hPa0 hCl0 hY (by omega) (by omega)
    (by simp only [C₁, X]; linarith) D hDc
  have hΛa : Ca * logScale N ^ ma ≤ C₁ * logScale N ^ m₂ := hmono Ca ma m₂ hCa.le (by omega) C₁ (by simp only [C₁]; linarith)
  have hΛh : Ch * logScale N ^ mh ≤ C₁ * logScale N ^ m₂ := hmono Ch mh m₂ hCh.le (by omega) C₁ (by simp only [C₁]; linarith)
  have hρ : 0 ≤ scRho N := by unfold scRho powScale; positivity
  obtain ⟨hvc, hvb⟩ := hvary F N L (Cl * logScale N ^ ml) hNv (hsetupZ false) hokZ hLOut Zh (Z L.I.a)
  have hyv1 : yv F L Z (Uhat F L χ Zh (Z L.I.a)) true = ypos F L true (Z (L.I.from' true)) := by
    funext i j t
    simp [yv]
  have hyv0 : yv F L Z (Uhat F L χ Zh (Z L.I.a)) false = fun i j t => ypos F L false (Z L.I.a) i j t +
      if F.mult L.I.a (Z L.I.a) i j = 0 then 0 else Qhat F L χ Zh (Z L.I.a) i j t := by
    funext i j t
    simp [yv, Qhat, Step.from']
  have hM : 0 ≤ L.h' := show 0 ≤ hMark N by unfold hMark sch1 powScale; positivity
  have htests : ∀ back, ArrTests F L χ back (Z (L.I.from' back)) (yv F L Z (Uhat F L χ Zh (Z L.I.a)) back) κ
      (Ct * logScale N ^ mt) (C₁ * logScale N ^ m₂) c₁ S₀ S := by
    intro back
    cases back
    · rw [hyv0]
      have h := pdt_arr_congr (F := F) (L := pdo_L P E N te jo) (L' := L) rfl rfl rfl rfl rfl rfl rfl rfl (hOf S hSf).1
      exact pdt_arr_mono h hΛh hc₁h hN2 hH.le hM (Real.rpow_nonneg hn0.le _) hd0
    · rw [hyv1]
      have h := pdt_arr_congr (F := F) (L := pdo_L P E N te jo) (L' := L) rfl rfl rfl rfl rfl rfl rfl rfl (hOa S hSa)
      exact pdt_arr_mono h hΛa hc₁a hN2 hH.le hM (Real.rpow_nonneg hn0.le _) hd0
  have houtT : ∀ back, OutTests F L χ back (Z (L.I.from' back)) (yv F L Z (Uhat F L χ Zh (Z L.I.a)) back) κ
      (Ct * logScale N ^ mt) c₁ S₀ S := by
    intro back
    cases back
    · rw [hyv0]
      have h := pdo_out_congr (F := F) (L := pdo_L P E N te jo) (L' := L) rfl rfl rfl rfl rfl (hOf S hSf).2
      exact pdo_out_mono h le_rfl hc₁h hN2 hH.le hd0
    · rw [hyv1]
      have h := pdo_out_congr (F := F) (L := pdo_L P E N te jo) (L' := L) rfl rfl rfl rfl rfl
        (hOo S hSo ⟨rfl, rfl, rfl, rfl⟩ hrl1)
      exact pdo_out_mono h hCt hc₁o hN2 hH.le hd0
  refine ⟨hsetupZ, hLOut, Zh, ξ, hξ, hsh.symm, ⟨S₀, S, ?_⟩, ?_⟩
  · refine ⟨hsol, hokZ, hlistm, htests, hmissing, fun back i hi k hk v hv => ?_, homit,
      fun _ back i hi t ht hiso => ?_, fun _ => hrlist, fun _ => houtT, hvc, hvb⟩
    · have h := Finset.mem_sdiff.mp hi
      refine hBa back i h.1 (fun hm => h.2 ?_) k hk v hv
      simp only [D, Finset.mem_union]
      cases back <;> tauto
    · exact (hLL.far rfl back i hi (fun k hk => hiso k fun h0 => hk (hLL.sub h0)) t ht).trans
        (mul_le_mul_of_nonneg_right hΛs (mul_nonneg hH.le (by unfold scD; positivity)))
  · have htiny : tiny (pdo_L P E N te jo) cg ≤ tiny L c₁ := pdo_tiny_mono L hc₁g hN2 hH.le
    have hs2 : 0 ≤ sStar2 E N := by
      unfold sStar2 charge Env.ε coreRadius
      positivity
    refine ⟨Sg, hSgc.trans ?_, hSgcan, hSgs.trans htiny, fun i hi => (hSgr i hi).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (hmono Cg mg m₂ hCg.le (by omega) C₁ (by simp only [C₁]; linarith)) hp0
    · exact mul_le_mul_of_nonneg_right (hmono Cg mg m₂ hCg.le (by omega) C₁ (by simp only [C₁]; linarith)) hs2

end ChaosF.Proofs
