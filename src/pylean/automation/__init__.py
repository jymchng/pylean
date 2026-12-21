"""Automation layer: proof search, simplification, arithmetic."""

from pylean.automation.simplifier import simp_goal, SIMPLE_SIMP_LEMMAS
from pylean.automation.tauto import tauto_goal
from pylean.automation.arithmetic import norm_num_goal
from pylean.automation.search import ProofSearch, SearchLimits, SearchResult

__all__ = ["simp_goal", "SIMPLE_SIMP_LEMMAS", "tauto_goal", "norm_num_goal",
           "ProofSearch", "SearchLimits", "SearchResult"]
