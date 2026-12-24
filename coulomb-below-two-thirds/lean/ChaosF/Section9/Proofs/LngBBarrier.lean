module

public import ChaosF.Section9.Proofs.LngBAttain
public import ChaosF.Section9.Proofs.LngBGroupImpulse
public import ChaosF.Section9.Proofs.LngBSeparated

/-! # A simultaneous velocity bound for groups with fast internal crossings -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory Classical

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

lemma lngB_barrier (S : Finset (Fin N)) {a t : ℝ} (ha : 0 < a) (V : Fin N → ℝ → ℝ)
    (hV : ∀ i, ContinuousOn (V i) (Icc 0 t)) (hz : ∀ i, V i 0 = 0)
    (himprove : ∀ v ∈ Icc 0 t, (∀ i ∈ S, ∀ w ∈ Icc 0 v, V i w ≤ a) →
      ∀ i ∈ S, V i v < a) :
    ∀ i ∈ S, ∀ v ∈ Icc 0 t, V i v < a := by
  let A := ⋃ i ∈ S, Icc 0 t ∩ {v | a ≤ V i v}
  have hc : IsClosed A := (Finset.finite_toSet S).isClosed_biUnion fun i _ =>
    (hV i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hsub : A ⊆ Icc 0 t := by
    intro v hv
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hv
    exact hi.1
  intro i hi v hv
  by_contra! h
  have hb : BddBelow A := ⟨0, fun _ hu => (hsub hu).1⟩
  have hne : A.Nonempty := ⟨v, mem_iUnion₂.mpr ⟨i, hi, hv, h⟩⟩
  have hm := hc.csInf_mem hne hb
  have hs := hsub hm
  obtain ⟨j, hj, _, hhit⟩ := mem_iUnion₂.mp hm
  refine (not_lt.mpr hhit) (himprove _ hs ?_ j hj)
  intro k hk w hw
  by_contra! hhigh
  have hwt : w ≤ t := hw.2.trans hs.2
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc hw.1
    ((hV k).mono (Icc_subset_Icc_right hwt))
    (show a ∈ Icc (V k 0) (V k w) by rw [hz]; exact ⟨ha.le,hhigh.le⟩)
  have hlt : x < w := lt_of_le_of_ne hx.2 (by intro h'; subst x; linarith)
  have hax : x ∈ A := mem_iUnion₂.mpr ⟨k, hk, ⟨hx.1, hx.2.trans hwt⟩, hx'.ge⟩
  exact (not_lt.mpr (csInf_le hb hax)) (hlt.trans_le hw.2)

theorem lngB_fast_group (hN : 2 ≤ N) (hf : ChaosData T pad Cf cf f)
    (D : Block N) (hD : Physical D T pad f) (hpad : D.tf < pad)
    (P : Pm) (hforce : ForceTests P D f) (H : Entries N) (hh : IsHistory D H)
    {a U : ℝ} (ha : 0 < a) (hU : 0 < U) (hscale : a + Cf * D.tf ≤ U)
    (hae : sc xe N ≤ a) (j : Fin N)
    (hsmall : sc xD N + ((grp D j).card : ℝ) * (16 * Real.pi * (charge N / D.ε) / U) ≤ (5/8) * a)
    (hmiss : ∀ i ∈ grp D j, ∀ k ∈ grp D j, i ≠ k →
      ¬ Meets D (sc xb N + 2 * D.tf * a) (10 * U) i k)
    (hnum : ∀ v ∈ Icc 0 D.tf, P.Lc N * (v + (N : ℝ) ^ (-10 : ℝ)) *
      (sc xb N + Real.sqrt (likelihoodScale N * charge N / sc xb N) +
        likelihoodScale N * charge N / sc xb N ^ 2) ≤ sc xe N / 8 ∧ v * (Cf * v) ≤ 1 / 8)
    {t : ℝ} (ht : t ∈ Icc 0 D.tf) (he : t ≤ entry D H j) :
    ‖(D.γ t j).2 - (D.bar t j).2‖ ≤ a := by
  let V := fun i v => ‖(D.γ v i).2 - (D.bar v i).2‖
  have hsub : Icc 0 t ⊆ Icc 0 D.tf := Icc_subset_Icc_right ht.2
  have hc (i) : ContinuousOn (V i) (Icc 0 t) := by
    have hb : ContinuousOn (fun v => (D.bar v i).2) (Icc 0 D.tf) :=
      fun v hv => ((lngB_bar_deriv D hD hpad i hv).continuousAt.continuousWithinAt).snd
    exact ((lngA_phys_vel D hD i).sub hb).norm.mono hsub
  have hz (i) : V i 0 = 0 := by simp [V, lngB_bar_zero D hD hpad i]
  refine (lngB_barrier (grp D j) ha V hc hz ?_ j (lngA_grp_self D j) t ⟨ht.1, le_rfl⟩).le
  intro v hv hvel i hi
  have hvD := hsub hv
  have hei : v ≤ entry D H i := by
    rw [lngB_group_entry D hD.omitted H hi]
    exact hv.2.trans he
  have hgrp := lngA_grp_eq D hi
  have hε := block_eps_pos D hN
  have hB : 0 ≤ 16 * Real.pi * (charge N / D.ε) / U := by unfold charge; positivity
  have hat : v ≤ att D H (2/3 * a) i := by
    apply le_csInf
    · exact ⟨D.tf + 1, Or.inl rfl⟩
    rintro w (hw | ⟨hw, hw'⟩)
    · rw [mem_singleton_iff.mp hw]; linarith [hvD.2]
    by_contra! hwv
    have hvel' (k) (hk : k ∈ grp D j) (x) (hx : x ∈ Icc 0 w) :=
      hvel k hk x ⟨hx.1, hx.2.trans hwv.le⟩
    have hcost := lngB_group_charge hN D hD H hh i hw (hwv.le.trans hei) hB
      (fun k hk hhit => by
        obtain ⟨hne, hk'⟩ := Finset.mem_erase.mp hk
        rw [hgrp] at hk'
        exact lngB_separated hN hf D hD hpad hU hscale i k hw
          (hvel' i hi) (hvel' k hk') (hmiss i hi k hk' hne.symm) hhit)
    rw [hgrp] at hcost
    linarith
  have herr := lngB_error hN hf D hD hpad H hh P hforce i hvD hei
    (by positivity : 0 ≤ 2/3 * a) hat ha.le (hvel i hi)
  obtain ⟨h₁,h₂⟩ := hnum v hvD
  have h₃ := mul_le_mul_of_nonneg_right h₂ ha.le
  unfold V
  linarith

end ChaosF.Proofs
