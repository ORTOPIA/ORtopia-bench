# Managing a household water tank under uncertain daily demand

A household without continuous water service buys potable water in bulk from a communal source at the beginning of the day. Its storage tank needs to be emptied periodically for cleaning. The person managing the tank must decide when to discard water already paid for and how much to buy for the day ahead. Keeping water can save a purchase, but the health cost of drinking it rises with the time since the last flush. Buying too little can leave household demand unmet. This is the residential water problem in Section 2.1 of Lee et al., *Optimal Policy for Inventory Management with Periodic and Controlled Resets*, physical PDF pages 9–11.

## The morning decision

The manager knows how much water is in the tank, the number of days since it was last emptied, and the outcomes of previous days. First the manager either keeps all the water or flushes the entire tank. A flush incurs a charge per unit discarded and immediately sets both the amount in storage and the elapsed time to zero. The manager then chooses any nonnegative real purchase quantity up to the remaining capacity. Both decisions are made before learning today's demand. A flush leaves the full capacity available for a purchase that same morning.

Demand is a nonnegative quantity drawn independently each day from the same distribution. The household consumes the smaller of demand and the amount available after purchase. Unmet demand incurs a penalty per unit and is lost. Unused water becomes the next morning's inventory. Consumed water incurs a health cost per unit at the age in effect after the flushing decision. Topping up the tank leaves that age in effect. Tomorrow's age is one day greater, so the morning after a flush has age one, whatever the demand was. Flushing is optional before the maximum permitted age and compulsory upon reaching it, even if the tank is empty.

## What the manager minimizes

Starting from a given morning inventory and age, choose a rule for successive mornings that minimizes the expected discounted sum of purchase costs, shortage penalties, health costs on water consumed, and charges for water flushed. The first day receives full weight. Each following day's weight is the preceding day's weight times a fixed factor from zero up to, but excluding, one. The horizon extends indefinitely. All three unit charges for purchase, shortage and flushing are nonnegative. The health rate is a nonnegative, nondecreasing function of elapsed time. Inventory, demand and purchases are water quantities that can take fractional values. Age is a nonnegative whole number of days.

Section 2.1 leaves the initial conditions, numerical capacity, reset interval, rates, health-cost schedule and demand distribution to the application. Initial inventory is the water found before the first decision. If it exceeds capacity, the household can flush it and buy within capacity. Starting with stored water can therefore have a different cost from starting fresh, even when the best purchase after every future flush is known.

## Ten synthetic operating cases

The supplied computation assigns each of ten households a precisely specified starting state and a synthetic demand distribution with finitely many rational amounts and probabilities. Each distribution governs every day of its own case. The calculation compares keeping and buying with flushing and buying fresh, including at all demand outcomes that can follow the chosen action. Exact rational dynamic programming gives both the expected cost from the specified morning and the cost from a fresh tank over the full discounted horizon.

In small_01, the tank holds 21 units and must be flushed at age five. Daily demand is 0, 8, 16 or 28 units with probabilities 2/15, 4/15, 2/5 and 1/5. Compare the eligible actions starting with 3.5 units at age four and those starting with a fresh, empty tank. The paper separately illustrates the model with a truncated-normal demand law and a weekly deadline on physical page 25.
