import Gamelib.Verification.Balance.Strong.Roles
import Gamelib.Verification.Balance.Strong.Study

/-! Strong computer players, and the question whether a balance result still changes with skill.

* `Lab.Thinker.player` searches with tries: chance, any number of seats, moves at the same time and hidden information.
* `Lab.Thinker.lessons` learns a small game as a whole and mixes its moves, as a bluff needs it.
* `Lab.sharpen`, `Lab.league` and `Lab.exploit` tune the numbers of a player against a pool, against itself or against one fixed player.
* `Lab.Roles` asks the same of a game with sides, characters or teams: one role alone, all roles in turn, and a table of all pairs.
* `Lab.sift` and `Lab.trade` search among whole choices, such as the members of a team.
* `Lab.climb` and `Lab.verdict` play one question with a budget that doubles.

The players are stronger than one simple idea, and they are still computer players. A stable result says that more budget for these players does not change it. It does not predict people. -/
