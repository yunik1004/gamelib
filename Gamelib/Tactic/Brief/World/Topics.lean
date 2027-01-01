import Gamelib.Tactic.Brief.World.Ask
import Gamelib.Verification.Balance.Dial
import Gamelib.Verification.Balance.Levels
import Gamelib.Verification.Balance.Luck
import Gamelib.Verification.Balance.Timed
import Gamelib.Verification.Evaluation.Reading.Result
import Gamelib.Verification.Evaluation.Reading.Set
import Gamelib.World.Check.Habits
import Gamelib.World.Check.Views
import Gamelib.World.Show.Camera
import Gamelib.World.Show.Figure
import Gamelib.World.Show.Tune

/-! The topics of all games in one world, sorted by what they ask about. `Ask.all` joins them. `Ask.choose` takes those that belong to a game, because it uses their words.

To ask about a new word, add it to the topic with the same meaning. Until then the word comes under a topic such as "Other numbers of the things", so it never stays without a question. -/

namespace Gamelib.DesignDoc.Brief.Ask
open Gamelib.World.Check

/-- Each game needs answers to these questions. -/
def every : List Ask := [
  {title := "Aims",types := [``Brief.Aim],asks := "What should the player learn, decide and feel, and which part of the game serves which aim?"},
  {title := "Start, end and what comes next",types := [``Game],
    asks := "How many people play and with what, how does a game start, who wins, loses or draws, what ends it in any case, and what follows an end and a defeat?"},
  {title := "Flow of play",types := [``Flow],asks := "What does the player do, learn and gain in which order, and where are the rests?"},
  {title := "Order of events",asks := "What happens first in a turn or a tick, what if two things happen at the same time, and who wins a tie?"},
  {title := "Controls",typed := [("screen",[``World.Show.Scheme])],
    asks := "Which input gives which order, what happens with an early press or two presses at once, can the player pause or change the speed, and does it work on each device?"},
  {title := "Length and pace",types := [``Pace,``Flow.Measure],
    asks := "How long is a session and each part of it, where does nothing happen, where too much, how long does anybody wait, does it stay open until the end, and what ends a stalemate?"},
  {title := "Ways to the goal and dead ends",types := [``Search,``Found],
    asks := "Can the goal be reached from each situation, where can somebody get stuck, which places, quests or parts does nobody reach, and can somebody make goods or points without end?"},
  {title := "Worth of each choice",types := [``Rates,``Habit,``Lab.Dial],
    asks := "Which choice is always the best or never worth it, do different plans win, and does repetition or one trick beat everything?"},
  {title := "Win rate and difficulty",types := [``Lab.Stored,``Lab.StoredTrials,``Lab.Claim,``Lab.Wins,``Lab.Trial,``Lab.Band,``Rates,``Fair],
    asks := "How often do weak, middle and strong players win on each difficulty, how much is skill and how much is luck, is each side and each random world fair, and does a lead decide the game?"},
  {title := "Computer players",types := [``World.Rule,``Lab.Player,``Game],
    asks := "What does each computer player see, want and do wrong, how fast does it react, and how do its levels of skill differ?"},
  {title := "Careless players and tricks",asks := "What happens if somebody presses any button, does nothing, repeats one move, stops in the middle, or uses the cheapest trick?"},
  {title := "First session",asks := "What does a new player meet first, which lesson teaches each skill, in which order and how fast do new things come, and who helps somebody that is stuck?"},
  {title := "Saving and return",
    asks := "What does the game keep, when, and what happens after a pause, a crash or a return after weeks, can a player take a move back, and can somebody load again until luck is good?"},
  {title := "Names and texts",typed := [("screen",[``World.Show.Texts,``Localization])],
    asks := "What does the player read, how long is the longest text in each language, and do the rules in the text say what the numbers do?"},
  {title := "Look",asks := "What does each person, thing and place look like, in which size and color, and which pictures and models does somebody have to make?"},
  {title := "Comfort and access",asks := "What helps people who see, hear, move or read in another way, and what protects from flashes, nausea and tired hands?"},
  {title := "Numbers to tune",types := [``Lab.Knob,``Lab.Dial],asks := "Which numbers decide the balance, how far can each one go before the game breaks, and who chose them?"},
  {title := "Speed on the device",asks := "How many things, pictures and sounds are there at most, how long is a tick, how much time and memory do they need, and what loads when?"}]

/-- Parts of a game that the world does not hold. -/
def shown : List Ask := [
  {title := "Camera",part := some "screen",types := [``World.Show.Camera,``World.Show.Shot,``Viewpoint],
    asks := "Where is the camera, whom does it follow, how much does it show, what does it do at a wall, and does something attack from outside of the picture?"},
  {title := "Screens and ways between them",part := some "screen",types := [``World.Show.Leaf],
    asks := "Which screens exist, what does each one show first, how do buttons and motion look, how many steps and seconds does each task take, and can each device and text size show it?"},
  {title := "Signs and answers to input",part := some "screen",types := [``World.Show.Row,``Views],
    asks := "What does the player see and feel at once after each order, hit, gain and refusal, and how does the screen show what will happen, why something failed and the motion between two ticks?"},
  {title := "Sounds",part := some "sound",types := [``World.Show.Row],
    asks := "Which event has which sound, which one wins if many come together, where does which music play, and does each important sound also have a picture?"},
  {title := "Figures in motion",part := some "figures",types := [``World.Show.Clip],
    asks := "Which parts and bones does each figure have, which clips and key poses, how do hair and cloth hang, how do eyes and lips move, and does the picture of a blow fit the time of its harm?"},
  {title := "Work of the artists",part := some "figures",asks := "How many parts, points and pictures may a figure use, how many frames must somebody draw, and what comes first?"},
  {title := "Meeting over the network",part := some "network",
    asks := "How do players find each other, how long do they wait, who plays with whom, what if somebody leaves or returns, and who judges people who cheat or insult?"},
  {title := "Delay and equal results",part := some "network",asks := "Who decides what happened, what does a player with a slow line see, and do all computers calculate the same?"},
  {title := "Pieces on the table",part := some "table",
    asks := "Which cards, boards and pieces are there, how many and how large, how do people set them up, and what if they run out or two rules disagree?"},
  {title := "Bodies of the players",part := some "headset",
    asks := "How tall is the player, what can each arm reach, sitting, standing or with one hand, when do arms get tired, how much room is free, and how large must a sign be?"},
  {title := "Moving without nausea",part := some "headset",asks := "Which ways to move and turn exist, and how much discomfort does each one give to people of each kind?"},
  {title := "Story and endings",part := some "story",types := [``Search,``Found],
    asks := "What happens in which order, which choices count, can the player see each ending, and does nobody speak about something before it happens?"},
  {title := "Secrets and attacks in free talk",part := some "freeTalk",types := [``Evaluation.Reading.Set,``Evaluation.Reading.Opinion],
    asks := "What does each character know, which acts can a talk cause, what if the player gives orders to the model, when does a talk end, and how does the game work without a model?"},
  {title := "Music and charts",part := some "music",types := [``World.Show.Chart],
    asks := "Which notes fall on which beat, can hands play them, how wide are the windows of the judgment, how is the delay of a device set, and how do charts grow harder?"},
  {title := "Growth between sessions",part := some "growth",
    asks := "What grows, how fast, what is the limit of a week, how many weeks until all is done, and can a newcomer catch up and play with others?"},
  {title := "Real money",part := some "money",types := [``Lab.Banner,``Lab.Prize,``Lab.Visitor,``Rates],
    asks := "What can money buy, what never, what is the chance of each thing, and how far does somebody get without money?"},
  {title := "Levels and their order",part := some "levels",types := [``Lab.Aimed,``Rates],
    asks := "Which levels or missions are there, what is new and the goal in each one, can each one be solved, how does the difficulty rise and rest, and what does a good result open or earn?"},
  {title := "Playing together",part := some "together",types := [``Seats,``Fair,``Rates],
    asks := "What changes with the number of players, does each one have a task, how long does one wait, can one player decide for all, and what happens to somebody who falls out or has no hope?"},
  {title := "Collection",part := some "collection",
    asks := "Where does each piece come from, how early and with which chance, does a missed one come back, how does it grow, change or get young ones, and is each one wanted by somebody?"}]

private def moved (c : Contents) : Bool := c.seen.first.things.any fun t => t.drive != .still || t.parts.any (·.belt != {})
private def bodies (c : Contents) : Bool := c.seen.first.things.any fun t => !t.parts.isEmpty && 0 < t.mass
private def sides (c : Contents) : Bool := 2 ≤ ((c.seen.things.filterMap fun t => if t.side == "" then none else some t.side).eraseDups).length

/-- Places, bodies and what fills the world. -/
def places : List Ask := [
  {title := "Places and ways",if_ := some bodies,types := [``World,``World.Thing,``Place,``Look,``Search],
    asks := "Which places are there, how large and how high, which ways join them and how long do they take, who can pass the narrow ones, and what shows the next goal?"},
  {title := "Bodies and their movement",on := ["stat walk","stat haste","stat jump","stat climb","stat steady","stat grip","stat slope","verb go","verb jump","verb climb","verb crouch",
    "meter crouch","stat air","stat boots","stat sleek","stat fly","stat falls:*","stat weight","stat face","fact layer"],
    asks := "How large is each body, how fast does it walk and stop, how high and far does it jump, and which steps, gaps and slopes can it take?"},
  {title := "Ground, steps and ladders",on := ["stat ladder","stat rail","stat rolling","stat ledge","area pad","area pit","area wet"],
    asks := "Which ground is slow, slippery, steep or deadly, where do ladders and rails lead, and does the player see it in time?"},
  {title := "Land that moves",if_ := some moved,asks := "Which bridges, belts, lifts and floors move, when, whom do they carry, does the safe land get smaller, and can it crush or trap somebody?"},
  {title := "Strength for the way",on := ["meter stamina","meter breath","meter energy","stat gees","verb sleep","verb wake","stat bed"],
    asks := "What costs strength or air, how fast does it come back, and how far does somebody get without a rest?"},
  {title := "Doors, locks and switches",on := ["stat door","stat switch","stat plate","stat latch","fact lock","fact logic","fact on","fact key","verb unlock","verb lock","verb press",
    "stat slidex","stat slidey","stat slidez","stat swing","stat delay","meter open","stat shut","tie through"],types := [``Search,``Found,``World,``World.Thing],
    asks := "What opens each door, where is its key before it is needed, what do switches and plates do, and can a door lock somebody in for ever?"},
  {title := "Water and swimming",on := ["area water","stat swim","verb rise","stat hull","stat draft","meter ballast","verb ballast","verb depth"],
    asks := "Where is water, how deep, who can swim, sail or dive, what floats or sinks, where does the flow carry a body, and how does somebody get out?"},
  {title := "Weather and seasons",on := ["area air","area rain","area icing","fact sky","fact season","meter wet","area cloud","stat heater"],
    asks := "Which weather comes when, what do wind, rain and cold change, and who knows it before?"},
  {title := "Day and calendar",on := ["stat day","meter hour","fact weekday","fact date","fact year","fact day"],
    asks := "How long is a day, what is open or special when, and what does a day without an act cost?"},
  {title := "Fire and heat",on := ["area fire","meter heat","fact burning","stat burn","stat cools","meter warmth","stat burns"],
    asks := "What burns or melts, how does fire spread, and what stops it?"},
  {title := "Light and shade",on := ["stat glow","meter light"],asks := "Where is light, what does it change for eyes and plants, and can the player still see the way?"},
  {title := "Blocks and digging",on := ["verb dig","verb build","stat block","stat dig","stat dig:*","stat hard","stat tier","stat span","fact stuff"],
    asks := "Which kinds of blocks exist, which tool breaks each one and how fast, what falls without a support, how far does an arm reach, and can somebody bury or lock in themselves?"},
  {title := "Materials that flow and react",on := ["verb pour","verb scoop","stat spread"],
    asks := "Which materials flow, lie or rise, which one sinks in which, what happens when two meet, and does the amount stay the same?"},
  {title := "Ropes, joints and machines",on := ["verb join","verb cut","verb reel","tie hinge","tie rope","tie rod","tie ball","tie weld","tie slide","stat drive","stat frees",
    "stat hingex","stat hingey","stat cloth","stat gear"],
    asks := "Which parts can join, how much does each joint or rope bear, what breaks first, and can a machine get energy from nothing?"},
  {title := "Planets and orbits",on := ["stat mu","verb orbit","stat nose","stat flux","stat airscale","fact to","verb berth"],
    asks := "What pulls with which force, which orbits and windows lead where, what does each way cost in fuel, and from where does nobody come back?"}]

/-- Vehicles and machines that carry somebody. -/
def vehicles : List Ask := [
  {title := "Vehicles",on := ["stat seats","tie seat","stat engine","stat rudder","stat motors","stat wheels","stat canvas","stat foils","verb board","verb gas","verb sail","verb steer",
    "verb brake","stat jets","stat jets:*","stat throttle","meter canvas","meter gas","meter gear","meter roll","meter pitch","meter yaw","verb canvas","verb gear","verb throttle",
    "verb sheet","verb push","verb yaw","verb pitch","verb land","verb leave","stat wash","stat rpm","fact post"],
    types := [``World,``World.Thing],
    asks := "Which vehicles are there, who steers, how many ride, how fast are they, how do they turn and stop, what breaks them, and is there work for each one?"},
  {title := "Setup and help for drivers",on := ["stat assist","stat aids","stat boost","stat drifts","verb slide","meter boost","verb clutch","verb manual","stat stances"],
    asks := "What can the player set before a drive, what does each setting cost and give, and does a help drive alone?"},
  {title := "Fuel, wear and stops",on := ["meter fuel","stat fuel","meter tread","meter tire","meter brakes","meter bottles","meter charge","verb dock","stat dry:*","meter battery",
    "verb fit","verb pit","stat empty","stat full","fact tire"],
    asks := "How far does a full tank lead, what wears out, where and how fast is it filled, and what if it is empty on the way?"},
  {title := "Damage and repair of vehicles",on := ["meter part:*","meter hole:*","meter water:*","stat brittle","stat crush","stat never","stat pumps","stat mends","verb pump"],
    asks := "Which parts break by what, what does each loss do, how fast can a crew repair it, what harms the load, and which signs come before the end?"},
  {title := "Loss of hold and stall",on := ["stat ice","meter ice","stat flaps","verb stick","stat steadies","stat gyro","meter flaps","stat airtop","stat gyroforce","stat stall",
    "stat slip","verb flaps","stat light"],
    asks := "When does the vehicle lose its hold or turn over, which signs warn before, and how does the driver get it back?"},
  {title := "Stations of a crew",on := ["stat crew","verb share","verb ping","stat reactor","meter share:*","verb mend"],
    asks := "Who does what on board, what if a station is empty, and how do people share power and news?"},
  {title := "Courses, gates and laps",on := ["stat gate","fact course","meter gates","stat place","fact leg"],
    asks := "Which way do racers take, how do a start, a pass and a penalty work, how fast is the best lap, which shortcut is fair, and how does somebody fall behind and come back?"},
  {title := "Tricks and their points",on := ["stat tricks","stat grinds","stat pop","verb grind","verb pop","meter balance","meter score","stat hold","meter needle","stat balance",
    "verb pose"],
    asks := "Which moves give points, how do chains and repetition count, how does a jury judge, what is a bad landing, and does one spot give points without end?"},
  {title := "Finding and hiding by sonar and radar",on := ["stat noise","stat noise:*","stat echo","stat radar","stat sonar"],
    asks := "How far is each one heard or seen at each speed, how wrong is the place, and can somebody stay unheard for ever?"}]

/-- Fights. -/
def fights : List Ask := [
  {title := "Harm and healing",on := ["meter health","meter shield","event hit","stat take","stat take:*","stat power","stat power:*","stat leech","stat tough"],
    asks := "Who can harm whom, how many hits does each one bear, what heals, and what happens with an empty meter?"},
  {title := "Attacks and moves",on := ["event swing","event landed","event launched","verb launch","verb fire","verb cancel","stat busy","stat firm","stat frail","stat stance:*"],
    asks := "Which attacks exist, with which windup, reach, harm, recovery and price, what follows from a hit, and do combos end?"},
  {title := "Weapons and magazines",on := ["verb reload","fact hand","verb draw"],
    asks := "Which weapon is good at which distance, where can it point, how many shots and seconds does it need, and how good is the aim?"},
  {title := "Guard, dodge and answers",on := ["verb guard","verb parry","verb dodge","stat guard","stat guard:*","meter poise","stat shell","stat parry","stat immune","stat immune:*",
    "stat mirror","stat mirror:*","stat warn:*","stat firm:*","stat counter","stat reflect"],
    asks := "What stops or avoids each attack, which sign comes how early, is there an answer to every attack, and what does a mistake cost?"},
  {title := "Grabs and throws of bodies",on := ["verb grab","verb hurl","verb release","stat lift","stat held"],
    asks := "Who can hold or push whom, how does somebody get free, and can a throw end a fight alone?"},
  {title := "States and effects",on := ["stat has:*","stat resist:*","event inflict","event cure","stat act","stat blank","stat endure","fact asleep","meter barred","meter since:*",
    "stat pace","stat blank:*"],asks := "Which states exist, how long do they last, do they add up, and who is safe from them?"},
  {title := "Powers, charge and special states",on := ["meter mana","meter rage","meter cool:*","meter uses:*","meter doll","meter gauge:*","fact form","fact own","fact body"],
    asks := "What fills a power, what does it cost, when is it back, and does it need an answer?"},
  {title := "Enemies and their habits",on := ["fact mind","fact aims","stat watch","fact intent","fact pattern","fact haunt","meter habit","stat lures","tie hate","fact layers"],
    asks := "Which enemies are there, how does each one fight, what signs does it give, how many attack at once, and what beats it?"},
  {title := "Waves and schedules",on := ["event wave","event cleared","stat waves","verb call","fact wave","verb summon","stat leak"],
    asks := "Who comes when and where, how does the strain grow, what are the breaks, and is there a way through each wave?"},
  {title := "Bosses and their parts",on := ["meter part","fact phase","stat phase","event phase"],
    asks := "Which parts and phases does a boss have, when is it open, and how does the player learn each phase?"},
  {title := "Sight, noise and hiding",on := ["stat sight","stat hearing","stat hide","stat cone","tie notice","stat veil"],
    asks := "Who notices whom at which distance, how long until it is sure, where can somebody hide, and when does the search end?"},
  {title := "Places to take and goals of a fight",on := ["stat capture","stat escort","stat nest","stat prize","good point","stat contested","stat land","meter capture","fact taking",
    "fact goal","fact stop","verb command"],
    asks := "What gives points, how long does it take to take a place, and can a side that is behind still win?"},
  {title := "Loot, gear and upgrades",on := ["stat loot","stat magnet","stat leech","stat bounty:*","fact wear:*","fact worn:*","verb wear","verb upgrade","meter level",
    "meter experience","meter xp","meter practice:*","stat picks","verb doff","verb hand","fact offer","verb pick","verb return","good level","good offer:*"],
    asks := "What does somebody find, earn or wear, with which chance, how much stronger does it make, and do different sets win?"},
  {title := "Draws with a chance",on := ["verb pull","event pulled","fact missed:*"],
    asks := "What can a draw give and with which chance, after how many misses is a win sure, what does a draw cost, and does the player see these numbers?"},
  {title := "Down, out and return",on := ["stat down","meter down","good life","stat downed","stat downs","meter blood","verb help"],
    asks := "What happens when somebody falls, who can help, where does one come back, and what does it cost?"},
  {title := "Towers that guard",on := ["stat turn","stat sell","verb upgrade","stat core","stat commands","meter lives"],
    asks := "Where can somebody build, how far does each tower reach, what beats which enemy, and can walls close every way?"},
  {title := "Style and grades",on := ["meter style","event rank","fact rank"],asks := "What gives style or a grade, does one repeated move give it too, and who reaches the best one?"}]

/-- Goods, work and money. -/
def goods : List Ask := [
  {title := "Money and prices",on := ["good coin","good gold","good money","good cash","good credit","stat price:*","meter price:*","stat pays:*","verb buy","verb sell","verb bid",
    "verb auction","stat market","stat buyer","stat endless","stat cut","stat least","verb raise","verb recall"],
    asks := "Where does money come from, where does it go, what does each thing cost, does a buyer gain by selling again, and what will prices be after weeks?"},
  {title := "Deals between two",on := ["verb offer","verb accept","verb give","verb swap","verb refuse","verb entrust","verb honor","fact owes:*","tie lent"],
    asks := "Who can trade what with whom, what if one cannot pay or goes away, and is a trade safe?"},
  {title := "Bags, stores and carrying",on := ["stat slots","stat room","stat load","stat most:*","stat store","stat hands","stat shelf","stat pile","stat collect","verb take","verb put",
    "verb drop","verb throw","stat cargo","verb fetch","verb arrange","good cured:*","stat grid","fact place:*","fact keeps:*","tie place"],
    asks := "How much can each one carry or store, what if it is full, and does nothing get lost for ever?"},
  {title := "Recipes and stations",on := ["stat craft","stat auto","fact recipe","meter job","verb make","verb work","stat skill","stat helper","stat breaks","stat broken","fact job",
    "fact halt","verb do","verb stop","verb salvage"],
    asks := "Which recipe needs what, where and how long, how good is the worst worker, and can all things be made from the start?"},
  {title := "Belts and carriers",on := ["tie flow","stat belt","fact wants"],asks := "How many goods pass in a second, which part is the narrowest, and why does a line stand still?"},
  {title := "Power nets",on := ["stat draw","stat yields","stat live","fact net"],asks := "Who gives and who needs power, what happens with too little, and can a net start again alone?"},
  {title := "Plants and animals",on := ["meter growth","fact grows","meter mood","verb reap","verb water","stat regrow:*","stat feast","stat harvests","meter harvests","meter dry",
    "stat drain","fact likes","fact pours","meter trust"],
    asks := "How long does each one grow, what does it need, when is it too late to start, and what does it earn in a day?"},
  {title := "Buildings and research",on := ["verb acquire"],
    asks := "What can somebody build or learn, in which order, for which price, when does it pay back, and is there only one best order?"},
  {title := "Wages, taxes and debts",on := ["meter debt","event unpaid","verb borrow","verb repay","stat credit","stat honest",
    "good arrears","good debt:*"],
    asks := "Who pays what and when, what if there is no money, and is there a way back from nothing?"}]

/-- People, groups and knowledge. -/
def people : List Ask := [
  {title := "Needs, moods and illness",on := ["meter hunger","meter thirst","meter rest","meter ill:*","meter calm","meter comfort","verb eat","stat meets","stat calm"],
    asks := "What does each one need, how fast does it run out, what happens at the end, and who dies of what?"},
  {title := "Plans of the day",on := ["fact routine","stat routine","fact doing","fact did:*","fact task"],
    asks := "Who is where at each hour, does everybody get there in time, and what changes the plan?"},
  {title := "Ties between people",on := ["tie liking","tie friend","tie trust","tie suspect","tie follows","tie league","tie lord","tie parent","stat liking"],
    asks := "How does a tie grow and fade, what does it open or change, and can it be bought?"},
  {title := "Peace, war and treaties",on := ["tie peace","verb propose","event agreed","event clash","stat attack","stat defense","stat general","meter weary","meter turmoil",
    "verb consent","verb decline","verb demand","verb withdraw","verb march","verb settle","verb halt","stat might","stat bold","stat crisis","tie war","tie peace_with_*","tie trade",
    "tie wed","tie began","good deed:*","good losses","fact general","fact war","fact scheme"],
    asks := "Who is whose enemy, which treaties exist, who breaks them at what price, and is the peace never broken or always?"},
  {title := "Groups and ranks",on := ["tie member","verb invite","verb enlist","verb promote","verb expel","verb resign","verb found","stat free","stat joiner","tie level:*"],
    asks := "How do groups form, what may each rank do, can a small one live beside a large one, and what happens if the leader goes or two members quarrel?"},
  {title := "Coming, going and queues",on := ["verb queue","verb enter","event matched","event quit","fact match","verb unqueue","meter fame","meter visit","meter waits","fact wish","fact stream",
    "fact away","stat homes","tie home","good won"],asks := "Who comes and leaves, why, how long do they wait, and what brings them back?"},
  {title := "Talk and knowledge",on := ["verb say","verb ask","verb talk","verb claim","fact knows:*","fact hears:*","fact said:*","fact claim:*","stat lies","stat bluffer","stat doubts",
    "verb doubt","verb block","good proof:*","good shown:*","fact seen:*","fact only_*","good card:*","fact map:*","verb answer","stat until"],
    asks := "Who knows what from whom, who can lie, how does news spread, and can each clue be found before it is needed?"},
  {title := "Truth and evidence",on := ["fact stays","stat chamber","good proof:*"],
    asks := "What really happened when and where, does the evidence leave one answer, and can a player find it without luck?"},
  {title := "Votes and secret roles",on := ["verb vote","verb convene","fact role","verb report","stat voter","fact claim"],
    asks := "Which roles are there for each number of players, what does each one know, what if a vote is a tie, and does each team win fairly?"},
  {title := "Rulers and heirs",on := ["meter age","stat heir","fact heir","fact ruler","tie heir","event crowned","meter people","verb entitle","tie ruler"],
    asks := "Who follows whom, what if there is no heir, and how do traits go on?"}]

/-- Turns, cards, boards and contests. -/
def contests : List Ask := [
  {title := "Sides",if_ := some sides,asks := "How many sides play, who belongs to which, are they equal or how do they differ, and what if one of them is gone?"},
  {title := "Turns and who may act",on := ["fact turns","stat initiative","stat acts","meter acts","meter wait","stat beat","verb pass","stat limit","stat ends","stat rounds",
    "stat rotate","stat answers","stat waits","meter round","stat more","stat fast","stat asked","verb undo","fact spare","fact from","stat each:steps","stat match","fact by","fact first",
    "fact last","fact now","fact passed","verb hasten","fact extra","fact queue","fact stage","fact line","fact wait"],
    asks := "Who acts when, what can somebody do in a turn, who chooses in secret, who can answer, how long does a turn last, and does the first one have an advantage?"},
  {title := "Cards and decks",on := ["fact zone","tie owner","meter place","verb play","verb drawn","stat rank","stat given","fact open","fact game","fact moves","fact stake"],
    asks := "Which cards are there, where do they lie, who sees them, what if a deck is empty, and does the text say what the card does?"},
  {title := "Skills, costs and effects",on := ["fact skills","event used","event fizzled","fact casting","stat bar","stat bar:*","stat taunt","stat pull","stat pull:*","stat veil",
    "stat can:*","stat cap:*","fact deed","fact used","fact skill"],
    asks := "What does each skill do and cost, whom can it reach, in which order do effects happen, and do chains end?"},
  {title := "Cells and boards",on := ["stat cell","fact grid","verb move","stat steps","meter steps","stat columns","stat cost","stat cost:*","stat halt","stat tall","stat ledge",
    "stat entry","stat floor","stat aside","tie room","tie road","fact way"],
    asks := "How large is the board, what does each step cost, what is cover, and what does the player see before a move?"},
  {title := "Dice and chances",on := ["verb roll","stat luck","fact luck"],types := [``Lab.Forecast,``Distribution,``Lab.Wins],
    asks := "Which chances does the player see, do they fit the real results, and how many bad rolls does a good player survive?"},
  {title := "Balls and how they fly",on := ["stat ball","stat drag","stat lift:spin","stat bounce","stat roll","stat drag:slow","stat drag:spin","stat fade"],
    asks := "How fast, far and high does each ball go, what do spin, wind and ground do, and can the player foresee it?"},
  {title := "Strokes, catches and tackles",on := ["verb kick","verb hit","verb catch","verb dribble","verb swing","verb serve","verb cast","stat arm","stat catch","stat keep",
    "stat hand:*","stat toss","stat hand","stat keeper","stat pitch"],
    asks := "Which strokes, throws and catches exist, how exact are they, when does a try fail, and what is the answer to each one?"},
  {title := "Fields, goals and rules of a contest",on := ["area goal","area goal:*","area field","event goal","event out","event whistle","fact serve","event fault","area box*",
    "area back*","area bench*","area centre*","area corner*","area court*","area dribble*","area end*","area foul*","area free*","area hoop*","area line*","area mound*","area net*",
    "area out*","area pitch*","area plate*","area rim*","area serve*","area small*","area spot*","area stand*","area start*","area strike*","area tee*","area throw*","area tip*",
    "area touchline*","area penalty*","area kickoff*","area inbound*","area goalkick*","fact bounces","fact server","fact taker","fact ready","fact number"],
    asks := "How large is the field, what counts as a point, a fault or out, how does play go on after a stop, and how are draws decided?"},
  {title := "Score, clock and periods",on := ["good goal","good set","good game","good strike","good foul","meter clock","meter period","stat clock","event period","fact winner",
    "fact winners","meter time","good league","good out","good stroke","good hole","good walk","good round","good match","good team","good hit","good fault","fact period"],
    asks := "What gives how many points, how long is each period, what stops the clock, and can the score still turn at the end?"},
  {title := "Roles, lineups and tactics",on := ["fact play","fact team","fact off"],
    asks := "Which roles and tactics exist, what beats what, does each role matter, and when can somebody change the team?"},
  {title := "Seasons, ladders and transfers",on := ["meter rating","stat rating","event season","stat level"],
    asks := "Who plays whom when, how do wins count, who rises or falls, and how does a poor club get better?"},
  {title := "Falling tiles and puzzles",on := ["verb rotate","verb match","stat cells","stat seed"],
    asks := "Does each level have a solution, is there only one where it should be, how many moves are free, and can the player undo?"}]

/-- All topics. -/
def all : List Ask := every ++ shown ++ places ++ vehicles ++ fights ++ goods ++ people ++ contests

end Gamelib.DesignDoc.Brief.Ask
