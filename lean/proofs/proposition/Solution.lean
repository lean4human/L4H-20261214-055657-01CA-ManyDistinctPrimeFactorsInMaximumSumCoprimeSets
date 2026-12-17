import Target
import Erdos879Core

private theorem exists_optimum (n : ℕ) : ∃ S, Erdos879.IsOptimal n S := by
  classical
  let candidates := (Finset.Icc 1 n).powerset.filter (Erdos879.IsAdmissible n)
  have emptyAdmissible : Erdos879.IsAdmissible n ∅ := by
    constructor <;> simp
  have hne : candidates.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      emptyAdmissible⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image candidates Erdos879.setWeight hne
  exact ⟨S, (Finset.mem_filter.mp hS).2, fun T hT =>
    hmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT.1, hT⟩)⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨N, hN⟩ := Erdos879.pnt_eventualOmegaAtMostTwo
  obtain ⟨M, hM⟩ := h 2 (by decide)
  let n := max N M + 1
  have hNn : N ≤ n := (le_max_left _ _).trans (Nat.le_succ _)
  have hMn : M < n := Nat.lt_succ_of_le (le_max_right _ _)
  obtain ⟨S, hS⟩ := exists_optimum n
  obtain ⟨a, ha, hmany⟩ := hM n hMn S hS.1 hS.2
  exact (not_lt_of_ge (hN n hNn S hS a ha)) hmany
