import Gamelib.Simulation.PartyBattle.Journey

/-! Turn-based role-playing battles from a menu, without a board: duels of creatures with a bench, a party against a group, rules with extra actions for a weakness, a timeline with waits, and gauges
that break. Give `Rules` with your values, pools, skills, kinds and functions, start a battle with `Rules.start`, play it with `Rules.play`, or play a whole dungeon with `Journey.play`.

* `Parts`: the data. `Acts`: one action. `Flow`: turns, views and reports. `Players`: computer players. `Journey`: series of battles and the checks of the content.

Limits: there are two sides and no positions apart from rows. An action works at once, so a player cannot answer in the middle of it, and nothing measures timing or the skill of the hands. A joint
skill needs `Skill.needs` and an own act that takes the turn of the partner, and a target for each single blow needs an own act. An own function (`Act.run`, a hook, `needs`) runs inside the thoughts of a player too, on the battle that it knows, so it
must not read what a view hides by other ways. The computer players do not plan for several battles. They only put a price on pools that last and on items. -/
